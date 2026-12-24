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
use tokens::{CompactTokenKind, PunctuationKind};

use language_core::ReferenceAccess;

// Unified Pratt precedence ladder (higher binds tighter):
//   0: ||
//   1: &&
//   2: == !=          (non-chaining comparison)
//   3: < <= > >=      (non-chaining comparison)
//   4: in             (domain membership over arithmetic operands)
//   5: |
//   6: ^
//   7: &
//   8: << >>          (with optional policy suffix; `>>` disallowed in static args)
//   9: + -            (with optional policy suffix)
//  10: * / %          (with optional policy suffix)
pub(crate) const PREC_OR: u8 = 0;
pub(crate) const PREC_AND: u8 = 1;
pub(crate) const PREC_EQUALITY: u8 = 2;
pub(crate) const PREC_ORDERING: u8 = 3;
pub(crate) const PREC_ARITH_MIN: u8 = 5;
pub(crate) const PREC_BITWISE_OR: u8 = 5;
pub(crate) const PREC_BITWISE_XOR: u8 = 6;
pub(crate) const PREC_BITWISE_AND: u8 = 7;
pub(crate) const PREC_SHIFT: u8 = 8;
pub(crate) const PREC_ADDITIVE: u8 = 9;
pub(crate) const PREC_MULTIPLICATIVE: u8 = 10;

#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub(crate) enum InfixTag {
    None = 0,
    Regular = 1,
    Greater = 2,
    Identifier = 3,
}

#[derive(Clone, Copy)]
pub(crate) struct InfixEntry {
    pub(crate) tag: InfixTag,
    pub(crate) precedence: u8,
    pub(crate) operator: BinaryOperator,
    pub(crate) policy: ArithmeticDomain,
}

const NONE_INFIX: InfixEntry = InfixEntry {
    tag: InfixTag::None,
    precedence: 0,
    operator: BinaryOperator::Add,
    policy: ArithmeticDomain::Exact,
};

const fn build_infix_table() -> [InfixEntry; 256] {
    use ArithmeticDomain::{Exact, Saturating, Trapping, Wrapping};
    use BinaryOperator::{
        Add, And, BitwiseAnd, BitwiseOr, BitwiseXor, Divide, Equal, Greater, GreaterOrEqual, Less,
        LessOrEqual, Modulo, Multiply, NotEqual, Or, ShiftLeft, Subtract,
    };

    let mut table = [NONE_INFIX; 256];
    const fn set_punct(
        table: &mut [InfixEntry; 256],
        punct: PunctuationKind,
        tag: InfixTag,
        precedence: u8,
        operator: BinaryOperator,
        policy: ArithmeticDomain,
    ) {
        table[CompactTokenKind::encode_punctuation(punct) as usize] = InfixEntry {
            tag,
            precedence,
            operator,
            policy,
        };
    }

    set_punct(
        &mut table,
        PunctuationKind::PipePipe,
        InfixTag::Regular,
        PREC_OR,
        Or,
        Exact,
    );
    set_punct(
        &mut table,
        PunctuationKind::AndAnd,
        InfixTag::Regular,
        PREC_AND,
        And,
        Exact,
    );
    set_punct(
        &mut table,
        PunctuationKind::EqualEqual,
        InfixTag::Regular,
        PREC_EQUALITY,
        Equal,
        Exact,
    );
    set_punct(
        &mut table,
        PunctuationKind::ExclamationEqual,
        InfixTag::Regular,
        PREC_EQUALITY,
        NotEqual,
        Exact,
    );
    set_punct(
        &mut table,
        PunctuationKind::LessEqual,
        InfixTag::Regular,
        PREC_ORDERING,
        LessOrEqual,
        Exact,
    );
    set_punct(
        &mut table,
        PunctuationKind::GreaterEqual,
        InfixTag::Regular,
        PREC_ORDERING,
        GreaterOrEqual,
        Exact,
    );
    set_punct(
        &mut table,
        PunctuationKind::Less,
        InfixTag::Regular,
        PREC_ORDERING,
        Less,
        Exact,
    );
    set_punct(
        &mut table,
        PunctuationKind::Greater,
        InfixTag::Greater,
        PREC_ORDERING,
        Greater,
        Exact,
    );

    table[CompactTokenKind::IDENTIFIER as usize] = InfixEntry {
        tag: InfixTag::Identifier,
        precedence: 4,
        operator: Or,
        policy: Exact,
    };

    set_punct(
        &mut table,
        PunctuationKind::Pipe,
        InfixTag::Regular,
        PREC_BITWISE_OR,
        BitwiseOr,
        Exact,
    );
    set_punct(
        &mut table,
        PunctuationKind::Caret,
        InfixTag::Regular,
        PREC_BITWISE_XOR,
        BitwiseXor,
        Exact,
    );
    set_punct(
        &mut table,
        PunctuationKind::Ampersand,
        InfixTag::Regular,
        PREC_BITWISE_AND,
        BitwiseAnd,
        Exact,
    );

    set_punct(
        &mut table,
        PunctuationKind::LessLess,
        InfixTag::Regular,
        PREC_SHIFT,
        ShiftLeft,
        Exact,
    );
    set_punct(
        &mut table,
        PunctuationKind::LessLessWrapping,
        InfixTag::Regular,
        PREC_SHIFT,
        ShiftLeft,
        Wrapping,
    );
    set_punct(
        &mut table,
        PunctuationKind::LessLessSaturating,
        InfixTag::Regular,
        PREC_SHIFT,
        ShiftLeft,
        Saturating,
    );
    set_punct(
        &mut table,
        PunctuationKind::LessLessTrapping,
        InfixTag::Regular,
        PREC_SHIFT,
        ShiftLeft,
        Trapping,
    );

    set_punct(
        &mut table,
        PunctuationKind::Plus,
        InfixTag::Regular,
        PREC_ADDITIVE,
        Add,
        Exact,
    );
    set_punct(
        &mut table,
        PunctuationKind::PlusWrapping,
        InfixTag::Regular,
        PREC_ADDITIVE,
        Add,
        Wrapping,
    );
    set_punct(
        &mut table,
        PunctuationKind::PlusSaturating,
        InfixTag::Regular,
        PREC_ADDITIVE,
        Add,
        Saturating,
    );
    set_punct(
        &mut table,
        PunctuationKind::PlusTrapping,
        InfixTag::Regular,
        PREC_ADDITIVE,
        Add,
        Trapping,
    );

    set_punct(
        &mut table,
        PunctuationKind::Minus,
        InfixTag::Regular,
        PREC_ADDITIVE,
        Subtract,
        Exact,
    );
    set_punct(
        &mut table,
        PunctuationKind::MinusWrapping,
        InfixTag::Regular,
        PREC_ADDITIVE,
        Subtract,
        Wrapping,
    );
    set_punct(
        &mut table,
        PunctuationKind::MinusSaturating,
        InfixTag::Regular,
        PREC_ADDITIVE,
        Subtract,
        Saturating,
    );
    set_punct(
        &mut table,
        PunctuationKind::MinusTrapping,
        InfixTag::Regular,
        PREC_ADDITIVE,
        Subtract,
        Trapping,
    );

    set_punct(
        &mut table,
        PunctuationKind::Asterisk,
        InfixTag::Regular,
        PREC_MULTIPLICATIVE,
        Multiply,
        Exact,
    );
    set_punct(
        &mut table,
        PunctuationKind::AsteriskWrapping,
        InfixTag::Regular,
        PREC_MULTIPLICATIVE,
        Multiply,
        Wrapping,
    );
    set_punct(
        &mut table,
        PunctuationKind::AsteriskSaturating,
        InfixTag::Regular,
        PREC_MULTIPLICATIVE,
        Multiply,
        Saturating,
    );
    set_punct(
        &mut table,
        PunctuationKind::AsteriskTrapping,
        InfixTag::Regular,
        PREC_MULTIPLICATIVE,
        Multiply,
        Trapping,
    );

    set_punct(
        &mut table,
        PunctuationKind::Slash,
        InfixTag::Regular,
        PREC_MULTIPLICATIVE,
        Divide,
        Exact,
    );
    set_punct(
        &mut table,
        PunctuationKind::SlashWrapping,
        InfixTag::Regular,
        PREC_MULTIPLICATIVE,
        Divide,
        Wrapping,
    );
    set_punct(
        &mut table,
        PunctuationKind::SlashSaturating,
        InfixTag::Regular,
        PREC_MULTIPLICATIVE,
        Divide,
        Saturating,
    );
    set_punct(
        &mut table,
        PunctuationKind::SlashTrapping,
        InfixTag::Regular,
        PREC_MULTIPLICATIVE,
        Divide,
        Trapping,
    );

    set_punct(
        &mut table,
        PunctuationKind::Percent,
        InfixTag::Regular,
        PREC_MULTIPLICATIVE,
        Modulo,
        Exact,
    );
    set_punct(
        &mut table,
        PunctuationKind::PercentWrapping,
        InfixTag::Regular,
        PREC_MULTIPLICATIVE,
        Modulo,
        Wrapping,
    );
    set_punct(
        &mut table,
        PunctuationKind::PercentSaturating,
        InfixTag::Regular,
        PREC_MULTIPLICATIVE,
        Modulo,
        Saturating,
    );
    set_punct(
        &mut table,
        PunctuationKind::PercentTrapping,
        InfixTag::Regular,
        PREC_MULTIPLICATIVE,
        Modulo,
        Trapping,
    );

    table
}

pub(crate) const INFIX_TABLE: [InfixEntry; 256] = build_infix_table();

/// Returns whether `punctuation` begins an arithmetic or bitwise infix chain
/// (`|`, `^`, `&`, `<<`, `+`, `-`, `*`, `/`, `%`, with optional arithmetic
/// policy suffix), reading directly from [`INFIX_TABLE`].
#[inline]
pub(crate) const fn is_arithmetic_infix_punctuation(punctuation: PunctuationKind) -> bool {
    let entry = INFIX_TABLE[CompactTokenKind::encode_punctuation(punctuation) as usize];
    matches!(entry.tag, InfixTag::Regular) && entry.precedence >= PREC_ARITH_MIN
}

/// Raw kinds include whitespace and comments, so only adjacent tokens
/// form a shift or attach a policy. The operator span covers just the two
/// angles. Advance past the whole spelling before skipping trailing trivia.
pub(crate) fn take_right_shift<'tokens, 'source>(
    input: Input<'tokens, 'source>,
) -> Option<(
    source_text::SourceSpan,
    ArithmeticDomain,
    Input<'tokens, 'source>,
)> {
    const GREATER: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Greater);
    const PERCENT: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Percent);
    const PIPE: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Pipe);
    const EXCLAMATION: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Exclamation);

    let [GREATER, GREATER, tail @ ..] = input.compact_kinds() else {
        return None;
    };
    if !input.is_contiguous_at(0) {
        return None;
    }
    let (policy, token_count) = match tail {
        [PERCENT, ..] if input.is_contiguous_at(1) => (ArithmeticDomain::Wrapping, 3),
        [PIPE, ..] if input.is_contiguous_at(1) => (ArithmeticDomain::Saturating, 3),
        [EXCLAMATION, ..] if input.is_contiguous_at(1) => (ArithmeticDomain::Trapping, 3),
        _ => (ArithmeticDomain::Exact, 2),
    };
    Some((
        input.raw_prefix_span(2),
        policy,
        input.after_raw_prefix(token_count),
    ))
}

pub(crate) fn insert_binary_expression(
    syntax_trees: &mut SyntaxTrees,
    left: ExpressionHandle,
    operator: BinaryOperator,
    policy: ArithmeticDomain,
    right: ExpressionHandle,
    span: source_text::SourceSpan,
) -> ExpressionHandle {
    syntax_trees.expressions.insert_spanned(
        ExpressionNode::Binary(TableBinaryExpression {
            policy,
            negation: false,
            left,
            operator,
            right,
        }),
        span,
    )
}

pub(crate) enum UnaryPrefix {
    Borrow(ReferenceAccess, source_text::SourceSpan),
    Operator(UnaryOperator, source_text::SourceSpan),
    Negate(source_text::SourceSpan),
    Acknowledge {
        error_span: source_text::SourceSpan,
        at_eof: bool,
        suspend: language_core::OperationalModality,
        block: language_core::OperationalModality,
    },
    Invoke {
        error_span: source_text::SourceSpan,
        at_eof: bool,
    },
    Move,
}

const UNARY_PREFIX_PUNCT: [bool; 256] = {
    let mut table = [false; 256];
    table[CompactTokenKind::encode_punctuation(PunctuationKind::At) as usize] = true;
    table[CompactTokenKind::encode_punctuation(PunctuationKind::Exclamation) as usize] = true;
    table[CompactTokenKind::encode_punctuation(PunctuationKind::Tilde) as usize] = true;
    table[CompactTokenKind::encode_punctuation(PunctuationKind::Dollar) as usize] = true;
    table[CompactTokenKind::encode_punctuation(PunctuationKind::Minus) as usize] = true;
    table
};

#[inline(always)]
pub(crate) fn may_start_unary_prefix(code: CompactTokenKind, input: &Input<'_, '_>) -> bool {
    if code.0 != CompactTokenKind::IDENTIFIER {
        return UNARY_PREFIX_PUNCT[code.0 as usize];
    }
    let Some(bytes) = input.first_spelling_bytes() else {
        return false;
    };
    matches!(
        bytes,
        b"move" | b"invoke" | b"block" | b"blocks" | b"suspend" | b"suspends"
    )
}

#[cold]
#[inline(never)]
pub(crate) fn take_unary_prefix<'tokens, 'source>(
    input: Input<'tokens, 'source>,
    context: ExpressionContext,
) -> Result<Option<(UnaryPrefix, Input<'tokens, 'source>)>, crate::ParseError> {
    let Some(code) = input.first_compact_kind() else {
        return Ok(None);
    };
    if !may_start_unary_prefix(code, &input) {
        return Ok(None);
    }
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
            let spelling = input.spelling(token);
            if matches!(spelling, "suspend" | "block") {
                if input.take_contextual(spelling).is_ok_and(|rest| {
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
            } else if matches!(spelling, "suspends" | "blocks") {
                take_acknowledgement(input, spelling)
            } else if spelling == "invoke" {
                let after_invoke = input.take_contextual("invoke")?;
                if starts_non_clause_call_target(after_invoke) {
                    let error_span = after_invoke
                        .first_source_span()
                        .unwrap_or_else(|| after_invoke.end_of_source_span());
                    let at_eof = after_invoke.is_empty();
                    return Ok(Some((
                        UnaryPrefix::Invoke { error_span, at_eof },
                        after_invoke,
                    )));
                }
                Ok(None)
            } else if spelling == "move" {
                let after_move = input.take_contextual("move")?;
                if after_move.at_name_like() || after_move.at_punctuation(PunctuationKind::Dollar) {
                    return Ok(Some((UnaryPrefix::Move, after_move)));
                }
                Ok(None)
            } else {
                Ok(None)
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
) -> Result<Option<(UnaryPrefix, Input<'tokens, 'source>)>, crate::ParseError> {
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
    let error_span = target
        .first_source_span()
        .unwrap_or_else(|| target.end_of_source_span());
    let at_eof = target.is_empty();
    Ok(Some((
        UnaryPrefix::Acknowledge {
            error_span,
            at_eof,
            suspend,
            block,
        },
        target,
    )))
}

pub(crate) fn apply_unary_prefix(
    syntax_trees: &mut SyntaxTrees,
    expression: ExpressionHandle,
    prefix: UnaryPrefix,
) -> Result<ExpressionHandle, crate::ParseError> {
    match prefix {
        UnaryPrefix::Borrow(access, span) => {
            // A loan diagnosis can point at the operator that forms it.
            Ok(syntax_trees.expressions.insert_spanned(
                ExpressionNode::Borrow(syntax_trees::expression::TableBorrowExpression {
                    target: expression,
                    access,
                }),
                span,
            ))
        }
        UnaryPrefix::Operator(operator, span) => Ok(syntax_trees.expressions.insert_spanned(
            ExpressionNode::Unary(TableUnaryExpression {
                operator,
                operand: expression,
            }),
            span,
        )),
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
            Ok(syntax_trees.expressions.insert_spanned(negated, span))
        }
        UnaryPrefix::Acknowledge {
            error_span,
            at_eof,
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
                let kind = if at_eof {
                    crate::ParseRefusalKind::UnexpectedEnd
                } else {
                    crate::ParseRefusalKind::InvalidSyntax
                };
                return Err(crate::ParseError::with_kind(
                    kind,
                    if suspend.is_possible() {
                        "`suspends`/`suspends?` is a call acknowledgement and must appear immediately before a call"
                    } else {
                        "`blocks`/`blocks?` is a call acknowledgement and must appear immediately before a call"
                    },
                    error_span,
                ));
            }
            Ok(expression)
        }
        UnaryPrefix::Invoke { error_span, at_eof } => {
            match syntax_trees.expressions.set_call_runtime_invoke(expression) {
                syntax_trees::expression::SetInvokeResult::Set => Ok(expression),
                syntax_trees::expression::SetInvokeResult::Duplicate => {
                    Err(crate::ParseError::with_kind(
                        crate::ParseRefusalKind::InvalidSyntax,
                        "duplicate `invoke` prefix; write `invoke` once before a runtime machine-value call",
                        error_span,
                    ))
                }
                syntax_trees::expression::SetInvokeResult::NotACall => {
                    let kind = if at_eof {
                        crate::ParseRefusalKind::UnexpectedEnd
                    } else {
                        crate::ParseRefusalKind::InvalidSyntax
                    };
                    Err(crate::ParseError::with_kind(
                        kind,
                        "`invoke` must appear immediately before a runtime machine-value call",
                        error_span,
                    ))
                }
            }
        }
        // `move` is accepted syntactically before names and dereferences and
        // leaves the underlying expression unchanged for ownership checking.
        UnaryPrefix::Move => Ok(expression),
    }
}
