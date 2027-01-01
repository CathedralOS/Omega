// We dispatch statement-leading tokens in a fixed priority order so multi-word
// constructs and retired-syntax diagnostics resolve unambiguously:
// 1. `transition` blocks (`parse_transition_block_handles`) and retired `asm`.
// 2. Irrefutable `let` destructuring patterns and proof-output bindings
//    (`parse_data_pattern_let`), which may expand into multiple statements.
// 3. Typed local declarations (`let name: T = ...;` / `mutable name: T = ...;`).
// 4. General statements: retired `if`/`relax`/`spawn { ... }`/`trap`, `_ = call();`
//    discards, `crash Trap|Abort;` (lowered to a terminal crash `TableTransition`),
//    and expression-led statements (assignments, compound assignments whose LHS
//    place is copied via `copy_compound_assignment_target`, implicit tail value
//    transitions before `}` or nested machine declarations, and `;`-terminated
//    calls or expressions).

// This module owns single-statement grammar and syntactic desugaring only.
// Block-level statement sequencing lives in `statements/sequence.rs`, and
// place/mutability/type checks happen in later stages.

use crate::declarations::items::starts_machine_declaration;
use crate::expressions::parse::parse_expression_handle;
use crate::statements::expressions::{
    expression_handle_to_statement_call, reject_retired_root_receiver,
};
use crate::statements::local_data::{
    copy_compound_assignment_target, parse_discard_statement_handle,
    parse_if_transition_statement_handle, parse_local_data,
};
use crate::token_input::cursor::{Input, ParseResult};
use crate::transitions::blocks::parse_transition_block_handles;
use arena::HandleSpan;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{BinaryOperator, ExpressionNode};
use syntax_trees::statement::{
    StatementHandle, StatementNode, TableAssignment, TableTransition, TransitionExit,
    TransitionGuardNode, TransitionTargetHandle, TransitionTargetNode,
};
use tokens::{CompactTokenKind, KeywordKind, PunctuationKind};

pub(crate) fn parse_statement_handles<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, HandleSpan<StatementHandle>> {
    const TRANSITION: u8 = CompactTokenKind::encode_keyword(KeywordKind::Transition);
    const LET: u8 = CompactTokenKind::encode_keyword(KeywordKind::Let);
    const IF: u8 = CompactTokenKind::encode_keyword(KeywordKind::If);

    let leading_word = if let Some(code) = input.first_compact_kind() {
        match code.0 {
            TRANSITION => return parse_transition_block_handles(syntax_trees, input),
            LET => {
                let after_let = input.after_raw_prefix(1);
                if let Some(parsed) =
                    crate::statements::destructuring::parse_data_pattern_let_after_let(
                        syntax_trees,
                        input,
                        after_let,
                    )?
                {
                    return Ok(parsed);
                }
                if let Some((binding, rest)) =
                    crate::statements::local_data::parse_local_data_after_let(
                        syntax_trees,
                        after_let,
                    )?
                {
                    let statement = syntax_trees.statements.insert_local_data_statement(binding);
                    let handle = syntax_trees.items.append_statement_handle(statement);
                    return Ok((HandleSpan::from_parts(handle, 1), rest));
                }
                Some("let")
            }
            IF => {
                let (statement, rest) = parse_if_transition_statement_handle(syntax_trees, input)?;
                let handle = syntax_trees.items.append_statement_handle(statement);
                return Ok((HandleSpan::from_parts(handle, 1), rest));
            }
            CompactTokenKind::IDENTIFIER => {
                let bytes = input.first_spelling_bytes().unwrap_or_default();
                match (bytes.len(), bytes.first().copied()) {
                    (3, Some(b'a')) if bytes == b"asm" => {
                        return Err(input.error_here_with_kind(
                            diagnostics::ParseRefusalKind::RetiredSyntax,
                            "assembly statements have been retired. Declare an `asm machine` and call it with explicit arguments",
                        ));
                    }
                    (7, Some(b'm')) if bytes == b"mutable" => {
                        if let Some((binding, rest)) = parse_local_data(syntax_trees, input)? {
                            let statement =
                                syntax_trees.statements.insert_local_data_statement(binding);
                            let handle = syntax_trees.items.append_statement_handle(statement);
                            return Ok((HandleSpan::from_parts(handle, 1), rest));
                        }
                        None
                    }
                    (1, Some(b'_')) | (4, Some(b't')) | (5, Some(b'r' | b's' | b'c')) => {
                        input.current_word_spelling()
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    } else {
        None
    };

    let (statement, rest) = parse_statement_handle(syntax_trees, input, leading_word)?;
    let handle = syntax_trees.items.append_statement_handle(statement);
    Ok((HandleSpan::from_parts(handle, 1), rest))
}

fn finish_semicolon_statement<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    node: StatementNode,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, StatementHandle> {
    let input = input.take_punctuation(PunctuationKind::Semicolon, ";")?;
    Ok((syntax_trees.statements.insert(node), input))
}

fn parse_statement_handle<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    leading_word: Option<&str>,
) -> ParseResult<'tokens, 'source, StatementHandle> {
    let (expression, input) = match leading_word {
        Some("if") => return parse_if_transition_statement_handle(syntax_trees, input),
        Some("relax") => {
            return Err(input.error_here(
                "`relax` has been removed; mutate fields directly and restore the invariant before any read, call, or exit",
            ));
        }
        Some("spawn")
            if input
                .restarted_after_first()
                .at_punctuation(PunctuationKind::LeftBrace) =>
        {
            return Err(input.error_here(
                "`spawn { ... }` was removed; spawn tasks through an explicit runtime capability that returns a linear `Task<T>`",
            ));
        }
        Some("_") => {
            let after_underscore = input.take_contextual("_")?;
            if after_underscore.at_punctuation(PunctuationKind::Equal) {
                return parse_discard_statement_handle(syntax_trees, after_underscore);
            }
            parse_expression_handle(syntax_trees, input)?
        }
        Some("trap") => {
            return Err(input.error_here(
                "statement `trap` is retired; write `crash Trap;` and publish a covering `crashes Trap` route",
            ));
        }
        Some("crash") => {
            let source_span = input.first_source_span().unwrap_or_default();
            let input = input.take_contextual("crash")?;
            let (cause, input) = input.take_identifier()?;
            let cause_name = cause.as_str(syntax_trees);
            let cause = match cause_name {
                "Trap" => syntax_trees::item::CrashCause::Trap,
                "Abort" => syntax_trees::item::CrashCause::Abort,
                _ => {
                    return Err(input.error_here(format!(
                        "unknown crash cause `{cause_name}`; expected `Trap` or `Abort`",
                    )));
                }
            };
            let input = input.take_punctuation(PunctuationKind::Semicolon, ";")?;
            let target = syntax_trees
                .statements
                .insert_transition_target(TransitionTargetNode::Terminal);
            return Ok((
                syntax_trees
                    .statements
                    .insert_transition_statement(TableTransition {
                        patterns: HandleSpan::empty(),
                        target,
                        continuation: TransitionTargetHandle::invalid(),
                        guard: TransitionGuardNode::Always,
                        proof_selectors: HandleSpan::empty(),
                        exit: TransitionExit::Crash(cause),
                        subject_count: 0,
                        ends_dispatch: true,
                        source_span,
                    }),
                input,
            ));
        }
        _ => parse_expression_handle(syntax_trees, input)?,
    };

    reject_retired_root_receiver(syntax_trees, expression)?;
    if let ExpressionNode::Call(call) = syntax_trees.expressions.expression(expression)
        && syntax_trees::root_bindings::is_root_binding_candidate(syntax_trees, call)
    {
        // The terminated statement can select an operation record in resolution.
        // Keep the existing root-binding diagnostic on an unterminated statement.
        if !input.at_punctuation(PunctuationKind::Semicolon) {
            syntax_trees::root_bindings::root_binding_declaration(syntax_trees, call).map_err(
                |error| {
                    crate::ParseError::at_source_span(
                        error.message,
                        error.source_span.unwrap_or(call.target.source_span()),
                    )
                },
            )?;
            input.take_punctuation(PunctuationKind::Semicolon, ";")?;
        }
        if let Some(uses) = input.file_qualifiers()
            && let Ok(binding) =
                syntax_trees::root_bindings::root_binding_declaration(syntax_trees, call)
        {
            uses.mark_root_operand(&binding.slot);
            uses.mark_root_operand(&binding.implementation);
        }
    }

    const EQUAL: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Equal);
    const SEMICOLON: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Semicolon);
    const RIGHT_BRACE: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::RightBrace);
    const PLUS_EQUAL: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::PlusEqual);
    const MINUS_EQUAL: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::MinusEqual);
    const ASTERISK_EQUAL: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::AsteriskEqual);
    const SLASH_EQUAL: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::SlashEqual);
    const PERCENT_EQUAL: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::PercentEqual);

    let next_code = input.first_compact_kind().map(|kind| kind.0);
    if next_code == Some(SEMICOLON) {
        let input = input.after_raw_prefix(1);
        let node = expression_handle_to_statement_call(syntax_trees, expression)
            .map_or(StatementNode::Expression(expression), StatementNode::Call);
        return Ok((syntax_trees.statements.insert(node), input));
    }
    if next_code == Some(EQUAL) {
        let input = input.after_raw_prefix(1);
        let (value, input) = parse_expression_handle(syntax_trees, input)?;
        return finish_semicolon_statement(
            syntax_trees,
            StatementNode::Assignment(TableAssignment {
                target: expression,
                value,
            }),
            input,
        );
    }
    if next_code == Some(RIGHT_BRACE) || starts_machine_declaration(input) {
        let target = syntax_trees
            .statements
            .insert_transition_target(TransitionTargetNode::Value(expression));
        let source_span = syntax_trees.expressions.source_span(expression);
        return Ok((
            syntax_trees
                .statements
                .insert_transition_statement(TableTransition {
                    patterns: HandleSpan::empty(),
                    target,
                    continuation: TransitionTargetHandle::invalid(),
                    guard: TransitionGuardNode::Always,
                    proof_selectors: HandleSpan::empty(),
                    exit: TransitionExit::Ordinary,
                    subject_count: 0,
                    ends_dispatch: true,
                    source_span,
                }),
            input,
        ));
    }
    if matches!(
        next_code,
        Some(PLUS_EQUAL | MINUS_EQUAL | ASTERISK_EQUAL | SLASH_EQUAL | PERCENT_EQUAL)
    ) {
        let Some(punctuation) = input.first_punctuation() else {
            unreachable!("matched compound assignment compact token code");
        };
        let (label, operator) = match punctuation {
            PunctuationKind::PlusEqual => ("+=", BinaryOperator::Add),
            PunctuationKind::MinusEqual => ("-=", BinaryOperator::Subtract),
            PunctuationKind::AsteriskEqual => ("*=", BinaryOperator::Multiply),
            PunctuationKind::SlashEqual => ("/=", BinaryOperator::Divide),
            PunctuationKind::PercentEqual => ("%=", BinaryOperator::Modulo),
            PunctuationKind::PlusWrapping
            | PunctuationKind::PlusSaturating
            | PunctuationKind::PlusTrapping
            | PunctuationKind::Plus
            | PunctuationKind::MinusWrapping
            | PunctuationKind::MinusSaturating
            | PunctuationKind::MinusTrapping
            | PunctuationKind::Arrow
            | PunctuationKind::Minus
            | PunctuationKind::AsteriskWrapping
            | PunctuationKind::AsteriskSaturating
            | PunctuationKind::AsteriskTrapping
            | PunctuationKind::Asterisk
            | PunctuationKind::SlashWrapping
            | PunctuationKind::SlashSaturating
            | PunctuationKind::SlashTrapping
            | PunctuationKind::Slash
            | PunctuationKind::PercentWrapping
            | PunctuationKind::PercentSaturating
            | PunctuationKind::PercentTrapping
            | PunctuationKind::Percent
            | PunctuationKind::LessLessWrapping
            | PunctuationKind::LessLessSaturating
            | PunctuationKind::LessLessTrapping
            | PunctuationKind::LessLess
            | PunctuationKind::LessEqual
            | PunctuationKind::Less
            | PunctuationKind::ColonColon
            | PunctuationKind::Colon
            | PunctuationKind::DotDotEqual
            | PunctuationKind::DotDot
            | PunctuationKind::Dot
            | PunctuationKind::EqualEqual
            | PunctuationKind::Equal
            | PunctuationKind::ExclamationEqual
            | PunctuationKind::Exclamation
            | PunctuationKind::GreaterEqual
            | PunctuationKind::Greater
            | PunctuationKind::Backslash
            | PunctuationKind::Dollar
            | PunctuationKind::At
            | PunctuationKind::AndAnd
            | PunctuationKind::Ampersand
            | PunctuationKind::PipePipe
            | PunctuationKind::Pipe
            | PunctuationKind::Apostrophe
            | PunctuationKind::Caret
            | PunctuationKind::Comma
            | PunctuationKind::Hash
            | PunctuationKind::LeftBrace
            | PunctuationKind::LeftBracket
            | PunctuationKind::LeftParen
            | PunctuationKind::RightBrace
            | PunctuationKind::RightBracket
            | PunctuationKind::RightParen
            | PunctuationKind::Semicolon
            | PunctuationKind::Question
            | PunctuationKind::Tilde => unreachable!("matched compound assignment operator"),
        };
        let read_target = copy_compound_assignment_target(syntax_trees, expression);
        if !read_target.is_valid() {
            return Err(input.error_here("compound assignment target must be a place"));
        }
        let operator_span = input.current_source_span();
        let input = input.take_punctuation(punctuation, label)?;
        let (right, input) = parse_expression_handle(syntax_trees, input)?;
        let value = crate::expressions::operators::insert_binary_expression(
            syntax_trees,
            read_target,
            operator,
            numerics::arithmetic::ArithmeticDomain::Exact,
            right,
            operator_span,
        );
        return finish_semicolon_statement(
            syntax_trees,
            StatementNode::Assignment(TableAssignment {
                target: expression,
                value,
            }),
            input,
        );
    }

    let input = input.take_punctuation(PunctuationKind::Semicolon, ";")?;
    if let Some(call) = expression_handle_to_statement_call(syntax_trees, expression) {
        Ok((
            syntax_trees.statements.insert(StatementNode::Call(call)),
            input,
        ))
    } else {
        Ok((
            syntax_trees
                .statements
                .insert(StatementNode::Expression(expression)),
            input,
        ))
    }
}

#[cfg(test)]
mod tests {
    use crate::tests::{parse_error, parse_source};

    #[test]
    fn statement_words_depend_on_the_next_nontrivia_token() {
        parse_source("machine run() { spawn /* comment */ (); _(); _ // comment\n = spawn(); }");
        let retired = parse_error("machine run() { spawn // comment\n { work(); } }");
        assert!(retired.message.contains("spawn { ... }"), "{retired:?}");
        let discard = parse_error("machine run() { _ /* comment */ = 1; }");
        assert!(
            discard.message.contains("only a call can follow"),
            "{discard:?}"
        );
    }
}
