// Operator precedence tables, right-shift policy suffix parsing, and unary
// prefix recognition/application for the expression parser.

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

// Logical and arithmetic chains each compare their own precedence values.
// Equality is the first logical tier that cannot be chained.
pub(crate) const EQUALITY_PRECEDENCE: u8 = 2;
const ORDERING_PRECEDENCE: u8 = 3;

// Both shift directions and all policy suffixes use the same tier.
pub(crate) const SHIFT_PRECEDENCE: u8 = 3;
const ADDITIVE_PRECEDENCE: u8 = 4;
const MULTIPLICATIVE_PRECEDENCE: u8 = 5;

/// O(1) lookup for logical chain operators over membership operands, returning
/// `(operator, precedence)` (higher binds tighter).
#[inline]
pub(crate) const fn lookup_logical_operator(
    punctuation: PunctuationKind,
) -> Option<(BinaryOperator, u8)> {
    Some(match punctuation {
        PunctuationKind::PipePipe => (BinaryOperator::Or, 0),
        PunctuationKind::AndAnd => (BinaryOperator::And, 1),
        PunctuationKind::EqualEqual => (BinaryOperator::Equal, EQUALITY_PRECEDENCE),
        PunctuationKind::ExclamationEqual => (BinaryOperator::NotEqual, EQUALITY_PRECEDENCE),
        PunctuationKind::LessEqual => (BinaryOperator::LessOrEqual, ORDERING_PRECEDENCE),
        PunctuationKind::GreaterEqual => (BinaryOperator::GreaterOrEqual, ORDERING_PRECEDENCE),
        PunctuationKind::Less => (BinaryOperator::Less, ORDERING_PRECEDENCE),
        PunctuationKind::Greater => (BinaryOperator::Greater, ORDERING_PRECEDENCE),
        PunctuationKind::PlusWrapping
        | PunctuationKind::PlusSaturating
        | PunctuationKind::PlusTrapping
        | PunctuationKind::PlusEqual
        | PunctuationKind::Plus
        | PunctuationKind::MinusWrapping
        | PunctuationKind::MinusSaturating
        | PunctuationKind::MinusTrapping
        | PunctuationKind::Arrow
        | PunctuationKind::MinusEqual
        | PunctuationKind::Minus
        | PunctuationKind::AsteriskWrapping
        | PunctuationKind::AsteriskSaturating
        | PunctuationKind::AsteriskTrapping
        | PunctuationKind::AsteriskEqual
        | PunctuationKind::Asterisk
        | PunctuationKind::SlashWrapping
        | PunctuationKind::SlashSaturating
        | PunctuationKind::SlashTrapping
        | PunctuationKind::SlashEqual
        | PunctuationKind::Slash
        | PunctuationKind::PercentWrapping
        | PunctuationKind::PercentSaturating
        | PunctuationKind::PercentTrapping
        | PunctuationKind::PercentEqual
        | PunctuationKind::Percent
        | PunctuationKind::LessLessWrapping
        | PunctuationKind::LessLessSaturating
        | PunctuationKind::LessLessTrapping
        | PunctuationKind::LessLess
        | PunctuationKind::ColonColon
        | PunctuationKind::Colon
        | PunctuationKind::DotDotEqual
        | PunctuationKind::DotDot
        | PunctuationKind::Dot
        | PunctuationKind::Equal
        | PunctuationKind::Exclamation
        | PunctuationKind::Backslash
        | PunctuationKind::Dollar
        | PunctuationKind::At
        | PunctuationKind::Ampersand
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
        | PunctuationKind::Tilde => return None,
    })
}

/// O(1) lookup for arithmetic chain operators over unary operands, returning
/// `(operator, precedence, policy)` in a single dispatch.
#[inline]
pub(crate) const fn lookup_arithmetic_operator(
    punctuation: PunctuationKind,
) -> Option<(BinaryOperator, u8, ArithmeticDomain)> {
    use ArithmeticDomain::{Exact, Saturating, Trapping, Wrapping};
    use BinaryOperator::{
        Add, BitwiseAnd, BitwiseOr, BitwiseXor, Divide, Modulo, Multiply, ShiftLeft, Subtract,
    };

    Some(match punctuation {
        PunctuationKind::Pipe => (BitwiseOr, 0, Exact),
        PunctuationKind::Caret => (BitwiseXor, 1, Exact),
        PunctuationKind::Ampersand => (BitwiseAnd, 2, Exact),
        PunctuationKind::LessLess => (ShiftLeft, SHIFT_PRECEDENCE, Exact),
        PunctuationKind::LessLessWrapping => (ShiftLeft, SHIFT_PRECEDENCE, Wrapping),
        PunctuationKind::LessLessSaturating => (ShiftLeft, SHIFT_PRECEDENCE, Saturating),
        PunctuationKind::LessLessTrapping => (ShiftLeft, SHIFT_PRECEDENCE, Trapping),
        PunctuationKind::Plus => (Add, ADDITIVE_PRECEDENCE, Exact),
        PunctuationKind::PlusWrapping => (Add, ADDITIVE_PRECEDENCE, Wrapping),
        PunctuationKind::PlusSaturating => (Add, ADDITIVE_PRECEDENCE, Saturating),
        PunctuationKind::PlusTrapping => (Add, ADDITIVE_PRECEDENCE, Trapping),
        PunctuationKind::Minus => (Subtract, ADDITIVE_PRECEDENCE, Exact),
        PunctuationKind::MinusWrapping => (Subtract, ADDITIVE_PRECEDENCE, Wrapping),
        PunctuationKind::MinusSaturating => (Subtract, ADDITIVE_PRECEDENCE, Saturating),
        PunctuationKind::MinusTrapping => (Subtract, ADDITIVE_PRECEDENCE, Trapping),
        PunctuationKind::Asterisk => (Multiply, MULTIPLICATIVE_PRECEDENCE, Exact),
        PunctuationKind::AsteriskWrapping => (Multiply, MULTIPLICATIVE_PRECEDENCE, Wrapping),
        PunctuationKind::AsteriskSaturating => (Multiply, MULTIPLICATIVE_PRECEDENCE, Saturating),
        PunctuationKind::AsteriskTrapping => (Multiply, MULTIPLICATIVE_PRECEDENCE, Trapping),
        PunctuationKind::Slash => (Divide, MULTIPLICATIVE_PRECEDENCE, Exact),
        PunctuationKind::SlashWrapping => (Divide, MULTIPLICATIVE_PRECEDENCE, Wrapping),
        PunctuationKind::SlashSaturating => (Divide, MULTIPLICATIVE_PRECEDENCE, Saturating),
        PunctuationKind::SlashTrapping => (Divide, MULTIPLICATIVE_PRECEDENCE, Trapping),
        PunctuationKind::Percent => (Modulo, MULTIPLICATIVE_PRECEDENCE, Exact),
        PunctuationKind::PercentWrapping => (Modulo, MULTIPLICATIVE_PRECEDENCE, Wrapping),
        PunctuationKind::PercentSaturating => (Modulo, MULTIPLICATIVE_PRECEDENCE, Saturating),
        PunctuationKind::PercentTrapping => (Modulo, MULTIPLICATIVE_PRECEDENCE, Trapping),
        PunctuationKind::PlusEqual
        | PunctuationKind::Arrow
        | PunctuationKind::MinusEqual
        | PunctuationKind::AsteriskEqual
        | PunctuationKind::SlashEqual
        | PunctuationKind::PercentEqual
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
        | PunctuationKind::PipePipe
        | PunctuationKind::Apostrophe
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
        | PunctuationKind::Tilde => return None,
    })
}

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
                let (access, input) = input.take_reference_access();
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
            PunctuationKind::PlusWrapping
            | PunctuationKind::PlusSaturating
            | PunctuationKind::PlusTrapping
            | PunctuationKind::PlusEqual
            | PunctuationKind::Plus
            | PunctuationKind::MinusWrapping
            | PunctuationKind::MinusSaturating
            | PunctuationKind::MinusTrapping
            | PunctuationKind::Arrow
            | PunctuationKind::MinusEqual
            | PunctuationKind::AsteriskWrapping
            | PunctuationKind::AsteriskSaturating
            | PunctuationKind::AsteriskTrapping
            | PunctuationKind::AsteriskEqual
            | PunctuationKind::Asterisk
            | PunctuationKind::SlashWrapping
            | PunctuationKind::SlashSaturating
            | PunctuationKind::SlashTrapping
            | PunctuationKind::SlashEqual
            | PunctuationKind::Slash
            | PunctuationKind::PercentWrapping
            | PunctuationKind::PercentSaturating
            | PunctuationKind::PercentTrapping
            | PunctuationKind::PercentEqual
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
            | PunctuationKind::GreaterEqual
            | PunctuationKind::Greater
            | PunctuationKind::Backslash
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
            | PunctuationKind::Question => Ok(None),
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
                keyword @ ("suspends" | "blocks") => take_acknowledgement(input, keyword),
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
        tokens::TokenKind::NumericLiteral(_)
        | tokens::TokenKind::StringLiteral
        | tokens::TokenKind::Whitespace
        | tokens::TokenKind::Comment(_) => Ok(None),
    }
}

fn starts_non_clause_call_target(rest: Input<'_, '_>) -> bool {
    let Some(token) = rest.first_token() else {
        return false;
    };
    match token.kind {
        tokens::TokenKind::Punctuation(PunctuationKind::LeftParen) => {
            crate::token_input::delimiters::starts_parenthesized_call(rest.compact_kinds())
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
        tokens::TokenKind::Punctuation(_)
        | tokens::TokenKind::Whitespace
        | tokens::TokenKind::Comment(_) => false,
    }
}

fn take_acknowledgement<'tokens, 'source>(
    input: Input<'tokens, 'source>,
    keyword: &str,
) -> Result<Option<(UnaryPrefix<'tokens, 'source>, Input<'tokens, 'source>)>, crate::ParseError> {
    use crate::contracts::effects::operational_modality;
    use language_core::OperationalModality::Never;

    let (first, following) = operational_modality(input.take_contextual(keyword)?)?;
    let second_word = following.current_word_spelling();
    let (second, target) = match second_word {
        Some(word @ ("suspends" | "blocks")) => {
            operational_modality(following.take_contextual(word)?)?
        }
        _ => (Never, following),
    };
    // Without a call target these contextual words can themselves be names.
    if !starts_non_clause_call_target(target) {
        return Ok(None);
    }
    let (suspend, block) = match (keyword, second_word) {
        ("suspends", Some("suspends")) => {
            return Err(following
                .error_here("duplicate `suspends` call acknowledgement; write it exactly once"));
        }
        ("blocks", Some("blocks")) => {
            return Err(following
                .error_here("duplicate `blocks` call acknowledgement; write it exactly once"));
        }
        ("blocks", Some("suspends")) => return Err(following.error_here(
            "call modifiers must be written `suspends[?] blocks[?]`, not `blocks[?] suspends[?]`",
        )),
        ("suspends", _) => (first, second),
        ("blocks", _) => (Never, first),
        _ => unreachable!("only call acknowledgement keywords reach this parser"),
    };
    Ok(Some((
        UnaryPrefix::Acknowledge {
            input: target,
            suspend,
            block,
        },
        target,
    )))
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
            // Literals absorb the sign directly so `-128i8` stays a single literal;
            // general expressions desugar to `0 - expr` with `negation: true` so
            // typing and diagnostics still distinguish unary negation from subtraction.
            let negated = match syntax_trees.expressions.expression(expression) {
                ExpressionNode::Integer(literal) => ExpressionNode::Integer(literal.negated()),
                ExpressionNode::Float(spelling) => {
                    ExpressionNode::Float(spelling.negated(syntax_trees, span))
                }
                ExpressionNode::Match(_)
                | ExpressionNode::Block(_)
                | ExpressionNode::SavedSubject(_)
                | ExpressionNode::ArrayLiteral(_)
                | ExpressionNode::Atomic(_)
                | ExpressionNode::Binary(_)
                | ExpressionNode::Boolean(_)
                | ExpressionNode::Cast(_)
                | ExpressionNode::Call(_)
                | ExpressionNode::UndeterminedNaN(_)
                | ExpressionNode::Indexed(_)
                | ExpressionNode::Membership(_)
                | ExpressionNode::Member(_)
                | ExpressionNode::Borrow(_)
                | ExpressionNode::Name { .. }
                | ExpressionNode::Range(_)
                | ExpressionNode::RequirementBinding(_)
                | ExpressionNode::StructLiteral(_)
                | ExpressionNode::String(_)
                | ExpressionNode::Unary(_)
                | ExpressionNode::TypeExpression(_)
                | ExpressionNode::ZeroValue(_) => {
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
        // `move` is accepted syntactically before names and dereferences and
        // leaves the underlying expression unchanged for ownership checking.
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
        PunctuationKind::PlusEqual
        | PunctuationKind::Arrow
        | PunctuationKind::MinusEqual
        | PunctuationKind::AsteriskEqual
        | PunctuationKind::SlashEqual
        | PunctuationKind::PercentEqual
        | PunctuationKind::ColonColon
        | PunctuationKind::Colon
        | PunctuationKind::DotDotEqual
        | PunctuationKind::DotDot
        | PunctuationKind::Dot
        | PunctuationKind::Equal
        | PunctuationKind::Exclamation
        | PunctuationKind::Backslash
        | PunctuationKind::Dollar
        | PunctuationKind::At
        | PunctuationKind::Ampersand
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
        | PunctuationKind::Tilde => "?",
    }
}
