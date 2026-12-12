use crate::expressions::context::ExpressionContext;
use crate::token_input::cursor::Input;
use numeric_literals::IntegerLiteral;
use numerics::arithmetic::ArithmeticDomain;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, TableBinaryExpression, TableUnaryExpression,
    UnaryOperator,
};
use tokens::PunctuationKind;

use language_core::ReferenceAccess;

/// O(1) lookup for logical chain operators over membership operands, returning
/// `(operator, precedence)` (higher binds tighter).
#[inline]
pub(crate) const fn lookup_logical_operator(
    punctuation: PunctuationKind,
) -> Option<(BinaryOperator, u8)> {
    Some(match punctuation {
        PunctuationKind::PipePipe => (BinaryOperator::Or, 0),
        PunctuationKind::AndAnd => (BinaryOperator::And, 1),
        PunctuationKind::EqualEqual => (BinaryOperator::Equal, 2),
        PunctuationKind::ExclamationEqual => (BinaryOperator::NotEqual, 2),
        PunctuationKind::LessEqual => (BinaryOperator::LessOrEqual, 3),
        PunctuationKind::GreaterEqual => (BinaryOperator::GreaterOrEqual, 3),
        PunctuationKind::Less => (BinaryOperator::Less, 3),
        PunctuationKind::Greater => (BinaryOperator::Greater, 3),
        _ => return None,
    })
}

/// O(1) lookup for arithmetic chain operators over unary operands, returning
/// `(operator, precedence, policy)` in a single dispatch.
#[inline]
pub(crate) const fn lookup_arithmetic_operator(
    punctuation: PunctuationKind,
) -> Option<(BinaryOperator, u8, ArithmeticDomain)> {
    Some(match punctuation {
        PunctuationKind::Pipe => (BinaryOperator::BitwiseOr, 0, ArithmeticDomain::Exact),
        PunctuationKind::Caret => (BinaryOperator::BitwiseXor, 1, ArithmeticDomain::Exact),
        PunctuationKind::Ampersand => (BinaryOperator::BitwiseAnd, 2, ArithmeticDomain::Exact),
        PunctuationKind::LessLess => (BinaryOperator::ShiftLeft, 3, ArithmeticDomain::Exact),
        PunctuationKind::LessLessWrapping => {
            (BinaryOperator::ShiftLeft, 3, ArithmeticDomain::Wrapping)
        }
        PunctuationKind::LessLessSaturating => {
            (BinaryOperator::ShiftLeft, 3, ArithmeticDomain::Saturating)
        }
        PunctuationKind::LessLessTrapping => {
            (BinaryOperator::ShiftLeft, 3, ArithmeticDomain::Trapping)
        }
        PunctuationKind::Plus => (BinaryOperator::Add, 4, ArithmeticDomain::Exact),
        PunctuationKind::PlusWrapping => (BinaryOperator::Add, 4, ArithmeticDomain::Wrapping),
        PunctuationKind::PlusSaturating => (BinaryOperator::Add, 4, ArithmeticDomain::Saturating),
        PunctuationKind::PlusTrapping => (BinaryOperator::Add, 4, ArithmeticDomain::Trapping),
        PunctuationKind::Minus => (BinaryOperator::Subtract, 4, ArithmeticDomain::Exact),
        PunctuationKind::MinusWrapping => (BinaryOperator::Subtract, 4, ArithmeticDomain::Wrapping),
        PunctuationKind::MinusSaturating => {
            (BinaryOperator::Subtract, 4, ArithmeticDomain::Saturating)
        }
        PunctuationKind::MinusTrapping => (BinaryOperator::Subtract, 4, ArithmeticDomain::Trapping),
        PunctuationKind::Asterisk => (BinaryOperator::Multiply, 5, ArithmeticDomain::Exact),
        PunctuationKind::AsteriskWrapping => {
            (BinaryOperator::Multiply, 5, ArithmeticDomain::Wrapping)
        }
        PunctuationKind::AsteriskSaturating => {
            (BinaryOperator::Multiply, 5, ArithmeticDomain::Saturating)
        }
        PunctuationKind::AsteriskTrapping => {
            (BinaryOperator::Multiply, 5, ArithmeticDomain::Trapping)
        }
        PunctuationKind::Slash => (BinaryOperator::Divide, 5, ArithmeticDomain::Exact),
        PunctuationKind::SlashWrapping => (BinaryOperator::Divide, 5, ArithmeticDomain::Wrapping),
        PunctuationKind::SlashSaturating => {
            (BinaryOperator::Divide, 5, ArithmeticDomain::Saturating)
        }
        PunctuationKind::SlashTrapping => (BinaryOperator::Divide, 5, ArithmeticDomain::Trapping),
        PunctuationKind::Percent => (BinaryOperator::Modulo, 5, ArithmeticDomain::Exact),
        PunctuationKind::PercentWrapping => (BinaryOperator::Modulo, 5, ArithmeticDomain::Wrapping),
        PunctuationKind::PercentSaturating => {
            (BinaryOperator::Modulo, 5, ArithmeticDomain::Saturating)
        }
        PunctuationKind::PercentTrapping => (BinaryOperator::Modulo, 5, ArithmeticDomain::Trapping),
        _ => return None,
    })
}

/// Right shift binds as tightly as left shift. It has no token, so the
/// arithmetic chain reads it from two touching `>` rather than this table.
pub(crate) const RIGHT_SHIFT_PRECEDENCE: u8 = 3;

/// Right shift has no token, so that a nested static argument list can
/// close one `>` at a time. Its policy suffix is the `%`, `|` or `!`
/// written immediately after the second `>`, with no space, so `a >>! b`
/// traps while `a >> !b` shifts by a negation.
pub(crate) fn take_right_shift_policy<'tokens, 'source>(
    shift: source_text::SourceSpan,
    input: Input<'tokens, 'source>,
) -> Result<(ArithmeticDomain, Input<'tokens, 'source>), crate::ParseError> {
    let Some(token) = input.first_token() else {
        return Ok((ArithmeticDomain::Exact, input));
    };
    let (punctuation, label, policy) = match token.punctuation() {
        Some(PunctuationKind::Percent) => {
            (PunctuationKind::Percent, "%", ArithmeticDomain::Wrapping)
        }
        Some(PunctuationKind::Pipe) => (PunctuationKind::Pipe, "|", ArithmeticDomain::Saturating),
        Some(PunctuationKind::Exclamation) => (
            PunctuationKind::Exclamation,
            "!",
            ArithmeticDomain::Trapping,
        ),
        _ => return Ok((ArithmeticDomain::Exact, input)),
    };
    let suffix = input.source_span(token);
    if suffix.source_id == shift.source_id && suffix.span.start == shift.span.end {
        return Ok((policy, input.take_punctuation(punctuation, label)?));
    }
    Ok((ArithmeticDomain::Exact, input))
}

pub(crate) fn insert_binary_expression(
    syntax_trees: &mut SyntaxTrees,
    left: ExpressionHandle,
    operator: BinaryOperator,
    policy: ArithmeticDomain,
    right: ExpressionHandle,
    span: source_text::SourceSpan,
) -> ExpressionHandle {
    let expression =
        syntax_trees
            .expressions
            .insert(ExpressionNode::Binary(TableBinaryExpression {
                policy,
                negation: false,
                left,
                operator,
                right,
            }));
    syntax_trees.expressions.set_source_span(expression, span);
    expression
}

pub(crate) enum UnaryPrefix<'tokens, 'source> {
    Borrow(ReferenceAccess, source_text::SourceSpan),
    Operator(UnaryOperator, source_text::SourceSpan),
    Negate(source_text::SourceSpan),
    Acknowledge {
        input: Input<'tokens, 'source>,
        suspend: language_core::OperationalModality,
        block: language_core::OperationalModality,
    },
    Move,
}

pub(crate) fn has_unary_expression_prefix(input: Input<'_, '_>) -> Result<bool, crate::ParseError> {
    take_unary_prefix(input, ExpressionContext::Default).map(|prefix| prefix.is_some())
}

fn starts_parenthesized_call(input: Input<'_, '_>) -> bool {
    let Ok(after_open) = input.take_punctuation(PunctuationKind::LeftParen, "(") else {
        return false;
    };
    let Some(close) = crate::token_input::delimiters::find_top_level_punctuation(
        after_open,
        PunctuationKind::RightParen,
    ) else {
        return false;
    };
    after_open
        .restarted_from(close + 1)
        .at_punctuation(PunctuationKind::LeftParen)
}

pub(crate) fn take_unary_prefix<'tokens, 'source>(
    input: Input<'tokens, 'source>,
    context: ExpressionContext,
) -> Result<Option<(UnaryPrefix<'tokens, 'source>, Input<'tokens, 'source>)>, crate::ParseError> {
    let Some(token) = input.first_token() else {
        return Ok(None);
    };
    match token.kind {
        tokens::TokenKind::Punctuation(punctuation) => match punctuation {
            PunctuationKind::At => {
                if context.allows_type_expression()
                    && crate::expressions::primary::starts_lifetime_reference_type(input)
                {
                    return Ok(None);
                }
                let borrow_span = input.source_span(token);
                let input = input.take_punctuation(PunctuationKind::At, "@")?;
                let (access, input) = input.take_reference_access()?;
                Ok(Some((UnaryPrefix::Borrow(access, borrow_span), input)))
            }
            PunctuationKind::Exclamation => Ok(Some((
                UnaryPrefix::Operator(UnaryOperator::LogicalNot, input.source_span(token)),
                input.take_punctuation(PunctuationKind::Exclamation, "!")?,
            ))),
            PunctuationKind::Tilde => Ok(Some((
                UnaryPrefix::Operator(UnaryOperator::BitwiseNot, input.source_span(token)),
                input.take_punctuation(PunctuationKind::Tilde, "~")?,
            ))),
            PunctuationKind::Dollar => Ok(Some((
                UnaryPrefix::Operator(UnaryOperator::Dereference, input.source_span(token)),
                input.take_punctuation(PunctuationKind::Dollar, "$")?,
            ))),
            PunctuationKind::Minus => Ok(Some((
                UnaryPrefix::Negate(input.source_span(token)),
                input.take_punctuation(PunctuationKind::Minus, "-")?,
            ))),
            _ => Ok(None),
        },
        tokens::TokenKind::Identifier | tokens::TokenKind::Keyword(_) => {
            match input.spelling(token) {
                keyword @ ("suspend" | "block") => {
                    if input.take_contextual(keyword).is_ok_and(|rest| {
                        match rest.current_word_spelling() {
                            Some(second @ ("block" | "suspend")) => rest
                                .take_contextual(second)
                                .is_ok_and(starts_non_clause_call_target),
                            _ => starts_non_clause_call_target(rest),
                        }
                    }) {
                        return Err(input.error_here_with_kind(
                            diagnostics::ParseRefusalKind::RetiredSyntax,
                            "singular `suspend`/`block` call acknowledgements are retired: write `suspends`/`suspends?` or `blocks`/`blocks?`",
                        ));
                    }
                    Ok(None)
                }
                "suspends" => {
                    let after_keyword = input.take_contextual("suspends")?;
                    if !starts_ack_target(strip_optional_question(after_keyword)) {
                        return Ok(None);
                    }
                    let (suspend, input) =
                        crate::contracts::effects::operational_modality(after_keyword)?;
                    if input.at_contextual("suspends") {
                        return Err(input.error_here(
                            "duplicate `suspends` call acknowledgement; write it exactly once",
                        ));
                    }
                    let (block, input) = if input.at_contextual("blocks") {
                        let after_block = input.take_contextual("blocks")?;
                        crate::contracts::effects::operational_modality(after_block)?
                    } else {
                        (language_core::OperationalModality::Never, input)
                    };
                    Ok(Some((
                        UnaryPrefix::Acknowledge {
                            input,
                            suspend,
                            block,
                        },
                        input,
                    )))
                }
                "blocks" => {
                    let after_keyword = input.take_contextual("blocks")?;
                    if !starts_ack_target(strip_optional_question(after_keyword)) {
                        return Ok(None);
                    }
                    let (block, input) =
                        crate::contracts::effects::operational_modality(after_keyword)?;
                    if input.at_contextual("suspends") {
                        return Err(input.error_here(
                            "call modifiers must be written `suspends[?] blocks[?]`, not `blocks[?] suspends[?]`",
                        ));
                    }
                    if input.at_contextual("blocks") {
                        return Err(input.error_here(
                            "duplicate `blocks` call acknowledgement; write it exactly once",
                        ));
                    }
                    Ok(Some((
                        UnaryPrefix::Acknowledge {
                            input,
                            suspend: language_core::OperationalModality::Never,
                            block,
                        },
                        input,
                    )))
                }
                "move" => {
                    let after_move = input.take_contextual("move")?;
                    if after_move.at_name_like()
                        || after_move.at_punctuation(PunctuationKind::Dollar)
                    {
                        return Ok(Some((UnaryPrefix::Move, after_move)));
                    }
                    Ok(None)
                }
                _ => Ok(None),
            }
        }
        _ => Ok(None),
    }
}

fn starts_non_clause_call_target(rest: Input<'_, '_>) -> bool {
    let Some(token) = rest.first_token() else {
        return false;
    };
    match token.kind {
        tokens::TokenKind::Punctuation(PunctuationKind::LeftParen) => {
            starts_parenthesized_call(rest)
        }
        tokens::TokenKind::NumericLiteral(_)
        | tokens::TokenKind::StringLiteral
        | tokens::TokenKind::Punctuation(
            PunctuationKind::Tilde
            | PunctuationKind::Exclamation
            | PunctuationKind::Dollar
            | PunctuationKind::At
            | PunctuationKind::Pipe,
        ) => true,
        tokens::TokenKind::Identifier => !matches!(
            rest.spelling(token),
            "requires"
                | "ensures"
                | "reaches"
                | "invokes"
                | "crashes"
                | "terminates"
                | "satisfies"
                | "suspends"
                | "blocks"
        ),
        tokens::TokenKind::Keyword(keyword) => keyword != tokens::KeywordKind::SelfValue,
        _ => false,
    }
}

fn strip_optional_question<'tokens, 'source>(
    rest: Input<'tokens, 'source>,
) -> Input<'tokens, 'source> {
    if rest.at_punctuation(PunctuationKind::Question) {
        rest.take_punctuation(PunctuationKind::Question, "?")
            .unwrap_or(rest)
    } else {
        rest
    }
}

fn starts_ack_target(rest: Input<'_, '_>) -> bool {
    match rest.current_word_spelling() {
        Some(keyword @ ("suspends" | "blocks")) => {
            rest.take_contextual(keyword).is_ok_and(|after_modifier| {
                starts_non_clause_call_target(strip_optional_question(after_modifier))
            })
        }
        _ => starts_non_clause_call_target(rest),
    }
}

pub(crate) fn apply_unary_prefix(
    syntax_trees: &mut SyntaxTrees,
    expression: ExpressionHandle,
    prefix: UnaryPrefix<'_, '_>,
) -> Result<ExpressionHandle, crate::ParseError> {
    match prefix {
        UnaryPrefix::Borrow(access, span) => {
            let borrow = syntax_trees.expressions.insert(ExpressionNode::Borrow(
                syntax_trees::expression::TableBorrowExpression {
                    target: expression,
                    access,
                },
            ));
            // A loan diagnosis can point at the operator that forms it.
            syntax_trees.expressions.set_source_span(borrow, span);
            Ok(borrow)
        }
        UnaryPrefix::Operator(operator, span) => {
            let expression =
                syntax_trees
                    .expressions
                    .insert(ExpressionNode::Unary(TableUnaryExpression {
                        operator,
                        operand: expression,
                    }));
            syntax_trees.expressions.set_source_span(expression, span);
            Ok(expression)
        }
        UnaryPrefix::Negate(span) => {
            let negated = match syntax_trees.expressions.expression(expression) {
                ExpressionNode::Integer(literal) => ExpressionNode::Integer(literal.negated()),
                ExpressionNode::Float(spelling) => {
                    ExpressionNode::Float(spelling.negated(syntax_trees, span))
                }
                _ => {
                    let zero = syntax_trees
                        .expressions
                        .insert(ExpressionNode::Integer(IntegerLiteral::zero()));
                    ExpressionNode::Binary(TableBinaryExpression {
                        policy: numerics::arithmetic::ArithmeticDomain::Exact,
                        negation: true,
                        left: zero,
                        operator: BinaryOperator::Subtract,
                        right: expression,
                    })
                }
            };
            let expression = syntax_trees.expressions.insert(negated);
            syntax_trees.expressions.set_source_span(expression, span);
            Ok(expression)
        }
        UnaryPrefix::Acknowledge {
            input,
            suspend,
            block,
        } => {
            if !syntax_trees.expressions.set_call_acknowledgement(
                expression,
                language_core::CallOperationalAcknowledgement {
                    acknowledges_suspend: suspend.is_possible(),
                    acknowledges_block: block.is_possible(),
                    suspend_modality: suspend,
                    block_modality: block,
                    ..Default::default()
                },
            ) {
                return Err(input.error_here(if suspend.is_possible() {
                    "`suspends`/`suspends?` is a call acknowledgement and must appear immediately before a call"
                } else {
                    "`blocks`/`blocks?` is a call acknowledgement and must appear immediately before a call"
                }));
            }
            Ok(expression)
        }
        UnaryPrefix::Move => Ok(expression),
    }
}

pub(crate) fn punctuation_label(punctuation: PunctuationKind) -> &'static str {
    match punctuation {
        PunctuationKind::PipePipe => "||",
        PunctuationKind::AndAnd => "&&",
        PunctuationKind::EqualEqual => "==",
        PunctuationKind::ExclamationEqual => "!=",
        PunctuationKind::LessEqual => "<=",
        PunctuationKind::GreaterEqual => ">=",
        PunctuationKind::Less => "<",
        PunctuationKind::Greater => ">",
        PunctuationKind::LessLess => "<<",
        PunctuationKind::Plus => "+",
        PunctuationKind::Minus => "-",
        PunctuationKind::Asterisk => "*",
        PunctuationKind::Slash => "/",
        PunctuationKind::Percent => "%",
        PunctuationKind::PlusWrapping => "+%",
        PunctuationKind::PlusSaturating => "+|",
        PunctuationKind::PlusTrapping => "+!",
        PunctuationKind::MinusWrapping => "-%",
        PunctuationKind::MinusSaturating => "-|",
        PunctuationKind::MinusTrapping => "-!",
        PunctuationKind::AsteriskWrapping => "*%",
        PunctuationKind::AsteriskSaturating => "*|",
        PunctuationKind::AsteriskTrapping => "*!",
        PunctuationKind::SlashWrapping => "/%",
        PunctuationKind::SlashSaturating => "/|",
        PunctuationKind::SlashTrapping => "/!",
        PunctuationKind::PercentWrapping => "%%",
        PunctuationKind::PercentSaturating => "%|",
        PunctuationKind::PercentTrapping => "%!",
        PunctuationKind::LessLessWrapping => "<<%",
        PunctuationKind::LessLessSaturating => "<<|",
        PunctuationKind::LessLessTrapping => "<<!",
        _ => "?",
    }
}
