/*
The expression grammar runs as a loop over an explicit frame stack. We keep
pending expression work in heap-backed frames. Nested expression and
constant-integer entries still charge the parser's nesting budget through
`Input::deepen`. The token cursor's `MAX_NESTING_DEPTH` also applies to type
references.

Each grammar rule that used to call back into the expression grammar now
pushes a frame recording where it stopped and asks the loop to parse the
nested expression (`Step::Descend`). When that expression is finished the loop
hands the result to the frame on top (`Step::Value`), which continues exactly
where the recursive rule would have resumed. Rules run their steps, arena
inserts and checks in the same order as the recursive grammar did, so the
syntax tables and the first reported error are unchanged.

Rules that leave the expression grammar (type references, static argument
lists and constant-integer probes) still enter it again through
`parse_expression_handle_in`; each such entry runs its own loop.
*/

use crate::errors::parse_error::ParseError;
use crate::expressions::context::ExpressionContext;
use crate::expressions::membership::extend_membership;
use crate::expressions::operators::{
    ARITHMETIC_OPERATORS, LOGICAL_OPERATORS, RIGHT_SHIFT_PRECEDENCE, UnaryPrefix,
    apply_unary_prefix, insert_binary_expression, punctuation_label, punctuation_policy,
    take_right_shift_policy, take_unary_prefix,
};
use crate::expressions::postfix::{
    build_call_expression_handle, finish_argument_lanes, parse_cast_suffix, parse_member_suffix,
    range_separator, take_range_separator, try_parse_static_machine_arguments,
};
use crate::expressions::primary::{
    spanned, starts_fixed_array_type, starts_lifetime_reference_type, try_applied_requirement_head,
    try_generic_type_operand, try_uninvoked_application,
};
use crate::patterns::bindings::{DestructureBinding, rewrite_destructure_guard_expression};
use crate::patterns::fields::DestructureFields;
use crate::token_input::cursor::{Input, ParseResult, parse_path_handle_span};
use crate::types::references::parse_type_reference_handle;
use arena::{Handle, HandleSpan};
use numeric_literals::IntegerLiteral;
use numerics::arithmetic::ArithmeticDomain;
use source_text::{SourceSpan, Span};
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, MatchFieldAction, MatchPattern,
    MatchSubjectCapture, StaticMachineArgument, TableCallExpression, TableDestructurePattern,
    TableIndexedExpression, TableMatchArm, TableMatchExpression, TableMatchField,
    TableRangeExpression, TableSavedSubject, TableStructLiteral, TableStructLiteralField,
};
use syntax_trees::identifier::{Identifier, JoinedSyntaxPath};
use syntax_trees::statement::TableOutcomeProofSelector;
use syntax_trees::types::{TypeReferenceHandle, TypeReferenceNode};
use tokens::{KeywordKind, NumericLiteralKind, PunctuationKind, TokenKind};

pub(crate) fn parse_expression_handle<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, ExpressionHandle> {
    parse_expression_handle_in(syntax_trees, input, ExpressionContext::Default)
}

pub(crate) fn parse_expression_handle_without_struct_literals<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, ExpressionHandle> {
    parse_expression_handle_in(syntax_trees, input, ExpressionContext::NoStructLiteral)
}

pub(crate) fn parse_expression_handle_without_struct_literals_or_membership<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, ExpressionHandle> {
    parse_expression_handle_in(
        syntax_trees,
        input,
        ExpressionContext::NoStructLiteralOrMembership,
    )
}

pub(crate) fn parse_proof_fact_expression_handle<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, ExpressionHandle> {
    crate::expressions::proof_facts::parse(syntax_trees, input, ExpressionContext::ProofFact)
}

pub(crate) fn parse_logical_proof_fact_expression_handle<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, ExpressionHandle> {
    crate::expressions::proof_facts::parse(syntax_trees, input, ExpressionContext::LogicalProofFact)
}

pub(crate) fn parse_const_integer_expression_handle<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, ExpressionHandle> {
    run_expression(syntax_trees, input, Goal::ConstInteger)
}

pub(crate) fn parse_expression_handle_in<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    context: ExpressionContext,
) -> ParseResult<'tokens, 'source, ExpressionHandle> {
    run_expression(syntax_trees, input, Goal::Expression(context))
}

/// The grammar rule a caller outside the loop asks for.
#[derive(Clone, Copy)]
pub(crate) enum Goal {
    Expression(ExpressionContext),
    ConstInteger,
    Postfix(ExpressionContext),
    DestructureFields,
}

pub(crate) enum Parsed {
    Expression(ExpressionHandle),
    DestructureFields(DestructureFields),
}

pub(crate) fn run<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    goal: Goal,
) -> Result<(Parsed, Input<'tokens, 'source>), ParseError> {
    let mut machine = Machine::default();
    let descent = match goal {
        Goal::Expression(context) => Descent::Expression(context),
        Goal::ConstInteger => Descent::ConstInteger,
        Goal::Postfix(context) => Descent::Postfix(PostfixContext {
            expression: context,
            stage: SuffixStage::AfterPrefixes,
        }),
        Goal::DestructureFields => Descent::DestructureFields,
    };
    let mut step = Step::Descend(descent, input);
    loop {
        step = match step {
            Step::Descend(descent, input) => machine.descend(syntax_trees, descent, input)?,
            Step::Value(value, input) => match machine.frames.pop() {
                None => return Ok((Parsed::Expression(value), input)),
                Some(frame) => machine.resume(syntax_trees, frame, value, input)?,
            },
            Step::Fields(fields, input) => match machine.frames.pop() {
                None => return Ok((Parsed::DestructureFields(fields), input)),
                Some(Frame::Match(state)) => {
                    machine.match_after_fields(syntax_trees, state, fields, input)?
                }
                Some(_) => unreachable!("destructure fields return to a match arm or the caller"),
            },
        };
    }
}

pub(crate) fn run_expression<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    goal: Goal,
) -> Result<(ExpressionHandle, Input<'tokens, 'source>), ParseError> {
    match run(syntax_trees, input, goal)? {
        (Parsed::Expression(expression), rest) => Ok((expression, rest)),
        (Parsed::DestructureFields(_), _) => {
            unreachable!("an expression goal finishes with an expression")
        }
    }
}

// Fields, indexes and calls form the operand before its prefixes. Casts
// apply afterward, so a cast changes a formed reference's displayed domains.
#[derive(Clone, Copy, PartialEq, Eq)]
enum SuffixStage {
    BeforePrefixes,
    AfterPrefixes,
}

#[derive(Clone, Copy)]
struct PostfixContext {
    expression: ExpressionContext,
    stage: SuffixStage,
}

#[derive(Clone, Copy)]
enum Descent {
    /// `parse_expression_handle_in`: one nesting level, then the logical chain.
    Expression(ExpressionContext),
    /// A constant integer: one nesting level, then the arithmetic chain.
    ConstInteger,
    Membership(ExpressionContext),
    Arithmetic(ExpressionContext),
    Unary(ExpressionContext),
    Postfix(PostfixContext),
    DestructureFields,
}

enum Step<'tokens, 'source> {
    Descend(Descent, Input<'tokens, 'source>),
    Value(ExpressionHandle, Input<'tokens, 'source>),
    Fields(DestructureFields, Input<'tokens, 'source>),
}

type StepResult<'tokens, 'source> = Result<Step<'tokens, 'source>, ParseError>;

#[derive(Clone, Copy, PartialEq, Eq)]
enum ChainKind {
    /// `||`, `&&`, equality and comparison over membership operands.
    Logical,
    /// Bitwise, shift, additive and multiplicative operators over unary operands.
    Arithmetic,
    /// The arithmetic chain of a static argument, written between `<` and
    /// `>`. There a `>` closes the list, so two touching `>` close two lists
    /// and a right shift is written in parentheses.
    StaticArgument,
}

/// An operator whose right operand is still being parsed, kept on the
/// machine's shared operator stack above its chain's base.
struct PendingOperator {
    left: ExpressionHandle,
    operator: BinaryOperator,
    precedence: u8,
    span: SourceSpan,
    policy: ArithmeticDomain,
}

enum Frame<'tokens, 'source> {
    /// Restores the caller's nesting depth (and constant position) when the
    /// expression it entered is finished.
    RestoreDepth {
        depth: u16,
        constant_position: Option<bool>,
    },
    /// A precedence chain waiting for its next operand; its pending
    /// operators sit on the shared operator stack from `base` upward.
    Chain {
        kind: ChainKind,
        context: ExpressionContext,
        base: usize,
    },
    /// Domain membership tests applied after the arithmetic operand.
    Membership {
        context: ExpressionContext,
    },
    /// Unary prefixes, on the shared prefix stack from `base` upward, applied
    /// to the finished postfix operand innermost first.
    Unary {
        base: usize,
        context: ExpressionContext,
        source_start: SourceSpan,
    },
    /// Postfix calls, indexes, members and casts after a primary operand.
    Suffixes {
        context: PostfixContext,
        source_start: SourceSpan,
    },
    Arguments(Box<ArgumentsFrame>),
    IndexStart(IndexSite),
    IndexEnd {
        site: IndexSite,
        start: ExpressionHandle,
        end_inclusive: bool,
    },
    Group,
    ArrayLiteral(Box<ArrayLiteralFrame<'tokens, 'source>>),
    StructLiteral(Box<StructLiteralFrame<'tokens, 'source>>),
    Match(Box<MatchFrame<'tokens, 'source>>),
    DestructureField(Box<DestructureFieldFrame<'tokens, 'source>>),
}

/// The collection an index applies to, its `[` and the suffix context.
#[derive(Clone, Copy)]
struct IndexSite {
    source_start: SourceSpan,
    collection: ExpressionHandle,
    operator_span: SourceSpan,
    context: PostfixContext,
}

struct ArgumentsFrame {
    source_start: SourceSpan,
    context: ExpressionContext,
    arguments: Vec<ExpressionHandle>,
    purpose: ArgumentsPurpose,
}

enum ArgumentsPurpose {
    /// A postfix call on the operand parsed so far.
    Call {
        callee: ExpressionHandle,
        machine_arguments: Box<[StaticMachineArgument]>,
        context: PostfixContext,
    },
    /// `Requirement::<...>::operation(...)` written as a primary operand.
    AppliedRequirement {
        receiver: ExpressionHandle,
        target: Identifier,
        machine_arguments: Box<[StaticMachineArgument]>,
    },
}

struct ArrayLiteralFrame<'tokens, 'source> {
    start: Input<'tokens, 'source>,
    values: Vec<ExpressionHandle>,
}

struct StructLiteralFrame<'tokens, 'source> {
    start: Input<'tokens, 'source>,
    constructor_name: Identifier,
    application_type: TypeReferenceHandle,
    context: ExpressionContext,
    fields: Vec<TableStructLiteralField>,
    name: Option<Identifier>,
}

struct MatchFrame<'tokens, 'source> {
    start: Input<'tokens, 'source>,
    subject: ExpressionHandle,
    capture: Handle<MatchSubjectCapture>,
    arms: Vec<TableMatchArm>,
    arm_start: Input<'tokens, 'source>,
    phase: MatchPhase,
    /// `match { ... }`: every arm but `_` is a condition.
    subjectless: bool,
}

enum MatchPhase {
    Subject,
    PatternHead,
    /// The condition of an arm of a match without a subject.
    Condition,
    PatternFields {
        head: ExpressionHandle,
    },
    Guard {
        pattern: TableDestructurePattern,
    },
    Value {
        pattern: MatchPattern,
    },
}

#[derive(Default)]
struct DestructureFieldsState {
    fields: Vec<TableMatchField>,
    has_rest: bool,
}

struct DestructureFieldFrame<'tokens, 'source> {
    state: DestructureFieldsState,
    member: Identifier,
    field_start: Input<'tokens, 'source>,
}

#[derive(Default)]
struct Machine<'tokens, 'source> {
    frames: Vec<Frame<'tokens, 'source>>,
    operators: Vec<PendingOperator>,
    prefixes: Vec<UnaryPrefix<'tokens, 'source>>,
}

impl<'tokens, 'source> Machine<'tokens, 'source> {
    fn descend(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        descent: Descent,
        input: Input<'tokens, 'source>,
    ) -> StepResult<'tokens, 'source> {
        match descent {
            Descent::Expression(context) => {
                let depth = input.depth();
                let input = input.deepen()?;
                self.frames.push(Frame::RestoreDepth {
                    depth,
                    constant_position: None,
                });
                let context = context.boolean();
                self.push_chain(ChainKind::Logical, context);
                Ok(Step::Descend(Descent::Membership(context), input))
            }
            Descent::ConstInteger => {
                let depth = input.depth();
                let constant_position = input.constant_position();
                let input = input.with_constant_position(true).deepen()?;
                self.frames.push(Frame::RestoreDepth {
                    depth,
                    constant_position: Some(constant_position),
                });
                let context = ExpressionContext::NoStructLiteral;
                self.push_chain(ChainKind::StaticArgument, context);
                Ok(Step::Descend(Descent::Unary(context), input))
            }
            Descent::Membership(context) => {
                self.frames.push(Frame::Membership { context });
                Ok(Step::Descend(Descent::Arithmetic(context), input))
            }
            Descent::Arithmetic(context) => {
                self.push_chain(ChainKind::Arithmetic, context);
                Ok(Step::Descend(Descent::Unary(context), input))
            }
            Descent::Unary(context) => {
                let prefix_start = input;
                let Some((first, mut input)) = take_unary_prefix(input, context)? else {
                    return Ok(Step::Descend(
                        Descent::Postfix(PostfixContext {
                            expression: context,
                            stage: SuffixStage::AfterPrefixes,
                        }),
                        input,
                    ));
                };
                let source_start = prefix_start.current_source_span();
                let base = self.prefixes.len();
                self.prefixes.push(first);
                while let Some((prefix, rest)) = take_unary_prefix(input, context)? {
                    self.prefixes.push(prefix);
                    input = rest;
                }
                self.frames.push(Frame::Unary {
                    base,
                    context,
                    source_start,
                });
                Ok(Step::Descend(
                    Descent::Postfix(PostfixContext {
                        expression: context,
                        stage: SuffixStage::BeforePrefixes,
                    }),
                    input,
                ))
            }
            Descent::Postfix(context) => {
                let Some(first) = input.tokens.first() else {
                    return self.primary(syntax_trees, input, context.expression);
                };
                self.frames.push(Frame::Suffixes {
                    context,
                    source_start: input.source_span(first),
                });
                self.primary(syntax_trees, input, context.expression)
            }
            Descent::DestructureFields => {
                let input = input.take_punctuation(PunctuationKind::LeftBrace, "{")?;
                self.destructure_fields(
                    syntax_trees,
                    DestructureFieldsState::default(),
                    input,
                    false,
                )
            }
        }
    }

    fn resume(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        frame: Frame<'tokens, 'source>,
        value: ExpressionHandle,
        input: Input<'tokens, 'source>,
    ) -> StepResult<'tokens, 'source> {
        match frame {
            Frame::RestoreDepth {
                depth,
                constant_position,
            } => {
                let mut rest = input.with_depth(depth);
                if let Some(constant_position) = constant_position {
                    rest = rest.with_constant_position(constant_position);
                }
                Ok(Step::Value(value, rest))
            }
            Frame::Chain {
                kind,
                context,
                base,
            } => self.chain_operand(syntax_trees, kind, context, base, value, input),
            Frame::Membership { context } => {
                let (expression, rest) = extend_membership(syntax_trees, value, input, context)?;
                Ok(Step::Value(expression, rest))
            }
            Frame::Unary {
                base,
                context,
                source_start,
            } => {
                let mut expression = value;
                while self.prefixes.len() > base {
                    let prefix = self.prefixes.pop().expect("prefix above its base");
                    expression = apply_unary_prefix(syntax_trees, expression, prefix)?;
                }
                self.suffixes(
                    syntax_trees,
                    PostfixContext {
                        expression: context,
                        stage: SuffixStage::AfterPrefixes,
                    },
                    expression,
                    input,
                    source_start,
                )
            }
            Frame::Suffixes {
                context,
                source_start,
            } => self.suffixes(syntax_trees, context, value, input, source_start),
            Frame::Arguments(mut frame) => {
                frame.arguments.push(value);
                let mut input = input;
                if input.at_punctuation(PunctuationKind::Comma) {
                    input = input.take_punctuation(PunctuationKind::Comma, ",")?;
                    if !input.at_punctuation(PunctuationKind::RightParen) {
                        let context = frame.context.value();
                        self.frames.push(Frame::Arguments(frame));
                        return Ok(Step::Descend(Descent::Expression(context), input));
                    }
                }
                self.finish_arguments(syntax_trees, *frame, input)
            }
            Frame::IndexStart(site) => {
                let Some(end_inclusive) = range_separator(&input) else {
                    return self.finish_index(syntax_trees, site, value, input);
                };
                self.range_end(syntax_trees, site, value, end_inclusive, input)
            }
            Frame::IndexEnd {
                site,
                start,
                end_inclusive,
            } => {
                let range =
                    syntax_trees
                        .expressions
                        .insert(ExpressionNode::Range(TableRangeExpression {
                            start,
                            end: value,
                            end_inclusive,
                        }));
                self.finish_index(syntax_trees, site, range, input)
            }
            Frame::Group => {
                let input = input.take_punctuation(PunctuationKind::RightParen, ")")?;
                Ok(Step::Value(value, input))
            }
            Frame::ArrayLiteral(mut frame) => {
                frame.values.push(value);
                if let Some(next) = input.take_comma()? {
                    self.frames.push(Frame::ArrayLiteral(frame));
                    return Ok(Step::Descend(
                        Descent::Expression(ExpressionContext::Default),
                        next,
                    ));
                }
                let ArrayLiteralFrame { start, values } = *frame;
                Ok(finish_array_literal(syntax_trees, start, values, input)?)
            }
            Frame::StructLiteral(mut frame) => {
                let name = frame.name.take().expect("struct literal field name");
                frame.fields.push(TableStructLiteralField { name, value });
                let input = if input.at_punctuation(PunctuationKind::Comma) {
                    input.take_punctuation(PunctuationKind::Comma, ",")?
                } else {
                    input
                };
                self.struct_literal_fields(syntax_trees, frame, input)
            }
            Frame::Match(state) => self.match_value(syntax_trees, state, value, input),
            Frame::DestructureField(frame) => {
                let DestructureFieldFrame {
                    state,
                    member,
                    field_start,
                } = *frame;
                let mut state = state;
                push_destructure_field(
                    syntax_trees,
                    &mut state,
                    field_start,
                    member,
                    MatchFieldAction::Equal(value),
                )?;
                self.destructure_fields(syntax_trees, state, input, true)
            }
        }
    }

    fn push_chain(&mut self, kind: ChainKind, context: ExpressionContext) {
        self.frames.push(Frame::Chain {
            kind,
            context,
            base: self.operators.len(),
        });
    }

    /// One operand of a precedence chain is finished: reduce the pending
    /// operators that bind at least as tightly as the next one, then wait for
    /// the next operand, or close the chain when no operator follows.
    fn chain_operand(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        kind: ChainKind,
        context: ExpressionContext,
        base: usize,
        mut expression: ExpressionHandle,
        input: Input<'tokens, 'source>,
    ) -> StepResult<'tokens, 'source> {
        // The lexer has no `>>` token. Two `>` that touch are a right shift
        // wherever an arithmetic operator may follow an operand.
        let right_shift = match kind {
            ChainKind::Arithmetic => input.take_right_shift(),
            ChainKind::Logical | ChainKind::StaticArgument => None,
        };
        let next = if let Some((span, rest)) = right_shift {
            let (policy, rest) = take_right_shift_policy(span, rest)?;
            Some((
                BinaryOperator::ShiftRight,
                RIGHT_SHIFT_PRECEDENCE,
                span,
                policy,
                rest,
            ))
        } else {
            let operators = match kind {
                ChainKind::Logical => LOGICAL_OPERATORS,
                ChainKind::Arithmetic | ChainKind::StaticArgument => ARITHMETIC_OPERATORS,
            };
            match operators
                .iter()
                .find(|(punctuation, _, _)| input.at_punctuation(*punctuation))
            {
                Some(&(punctuation, operator, precedence)) => Some((
                    operator,
                    precedence,
                    input.current_source_span(),
                    punctuation_policy(punctuation),
                    input.take_punctuation(punctuation, punctuation_label(punctuation))?,
                )),
                None => None,
            }
        };
        let Some((operator, precedence, operator_span, policy, after_operator)) = next else {
            while self.operators.len() > base {
                let pending = self.operators.pop().expect("operator above its base");
                expression = insert_binary_expression(
                    syntax_trees,
                    pending.left,
                    pending.operator,
                    pending.policy,
                    expression,
                    pending.span,
                );
            }
            return Ok(Step::Value(expression, input));
        };
        // A group starts its own chain. Within this one, a second comparison
        // needs parentheses even when equality and ordering have different precedences.
        if kind == ChainKind::Logical
            && precedence >= 2
            && let Some(pending) = self.operators[base..].last()
            && pending.precedence >= 2
        {
            let message = if pending.operator == BinaryOperator::Less
                && operator == BinaryOperator::Greater
                && after_operator.at_punctuation(PunctuationKind::LeftParen)
            {
                "comparison operators cannot be chained without parentheses; use `name::<T>(...)` for a generic call"
            } else {
                "comparison operators cannot be chained without parentheses"
            };
            return Err(input.error_here(message));
        }
        while self.operators.len() > base {
            if self.operators.last().expect("pending operator").precedence < precedence {
                break;
            }
            let pending = self.operators.pop().expect("pending operator");
            expression = insert_binary_expression(
                syntax_trees,
                pending.left,
                pending.operator,
                pending.policy,
                expression,
                pending.span,
            );
        }
        let input = after_operator;
        // A constant position is folded before any operand is typed, and
        // folding a suffixed operator as the bare Exact one would drop its
        // policy without a word. Reject it at the operator, however deeply
        // the constant nests it.
        if policy != ArithmeticDomain::Exact && input.constant_position() {
            return Err(ParseError::at_source_span(
                format!(
                    "the policy operator `{}{}` is not available in a constant expression yet; use it in executable machine code",
                    operator.display_name(),
                    policy.operator_suffix(),
                ),
                operator_span,
            ));
        }
        self.operators.push(PendingOperator {
            left: expression,
            operator,
            precedence,
            span: operator_span,
            policy,
        });
        self.frames.push(Frame::Chain {
            kind,
            context,
            base,
        });
        let lower = match kind {
            ChainKind::Logical => Descent::Membership(context),
            ChainKind::Arithmetic | ChainKind::StaticArgument => Descent::Unary(context),
        };
        Ok(Step::Descend(lower, input))
    }

    /// Postfix calls, indexes, member projections and casts, applied left
    /// to right to the operand parsed so far.
    fn suffixes(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        context: PostfixContext,
        mut expression: ExpressionHandle,
        mut input: Input<'tokens, 'source>,
        source_start: SourceSpan,
    ) -> StepResult<'tokens, 'source> {
        loop {
            if input.at_expression_arguments() {
                let (machine_arguments, rest) =
                    try_parse_static_machine_arguments(syntax_trees, input)?.ok_or_else(|| {
                        input.error_here("expected explicit generic arguments followed by a call")
                    })?;
                let after_open = rest.take_punctuation(PunctuationKind::LeftParen, "(")?;
                return self.begin_arguments(
                    syntax_trees,
                    context.expression,
                    ArgumentsPurpose::Call {
                        callee: expression,
                        machine_arguments,
                        context,
                    },
                    after_open,
                    source_start,
                );
            }

            if input.at_punctuation(PunctuationKind::LeftParen) {
                let after_open = input.take_punctuation(PunctuationKind::LeftParen, "(")?;
                return self.begin_arguments(
                    syntax_trees,
                    context.expression,
                    ArgumentsPurpose::Call {
                        callee: expression,
                        machine_arguments: Box::default(),
                        context,
                    },
                    after_open,
                    source_start,
                );
            }

            if input.at_punctuation(PunctuationKind::LeftBracket) {
                let operator_span = input
                    .tokens
                    .first()
                    .map(|token| input.source_span(token))
                    .expect("recognized index punctuation has a source token");
                let input = input.take_punctuation(PunctuationKind::LeftBracket, "[")?;
                let site = IndexSite {
                    source_start,
                    collection: expression,
                    operator_span,
                    context,
                };
                if let Some(end_inclusive) = range_separator(&input) {
                    return self.range_end(
                        syntax_trees,
                        site,
                        ExpressionHandle::invalid(),
                        end_inclusive,
                        input,
                    );
                }
                self.frames.push(Frame::IndexStart(site));
                return Ok(Step::Descend(
                    Descent::Expression(context.expression.value()),
                    input,
                ));
            }

            if input.at_punctuation(PunctuationKind::Dot) {
                (expression, input) = parse_member_suffix(syntax_trees, expression, input)?;
                continue;
            }

            // Accesses form the operand before its prefixes. A cast then
            // applies to that completed operand, including a formed borrow.
            if context.stage == SuffixStage::AfterPrefixes && input.at_keyword(KeywordKind::As) {
                (expression, input) = parse_cast_suffix(syntax_trees, expression, input)?;
                continue;
            }

            break;
        }
        Ok(Step::Value(expression, input))
    }

    /// The separator after an index start (or right after `[`) makes the
    /// index a range; parse its optional end.
    fn range_end(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        site: IndexSite,
        start: ExpressionHandle,
        end_inclusive: bool,
        input: Input<'tokens, 'source>,
    ) -> StepResult<'tokens, 'source> {
        let separator = input.error_here("inclusive range `..=` requires an end expression");
        let input = take_range_separator(input, end_inclusive)?;
        if input.at_punctuation(PunctuationKind::RightBracket) {
            if end_inclusive {
                return Err(separator);
            }
            let range =
                syntax_trees
                    .expressions
                    .insert(ExpressionNode::Range(TableRangeExpression {
                        start,
                        end: ExpressionHandle::invalid(),
                        end_inclusive,
                    }));
            return self.finish_index(syntax_trees, site, range, input);
        }
        self.frames.push(Frame::IndexEnd {
            site,
            start,
            end_inclusive,
        });
        Ok(Step::Descend(
            Descent::Expression(site.context.expression.value()),
            input,
        ))
    }

    fn finish_index(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        site: IndexSite,
        index: ExpressionHandle,
        input: Input<'tokens, 'source>,
    ) -> StepResult<'tokens, 'source> {
        let input = input.take_punctuation(PunctuationKind::RightBracket, "]")?;
        let expression =
            syntax_trees
                .expressions
                .insert(ExpressionNode::Indexed(TableIndexedExpression {
                    collection: site.collection,
                    index,
                }));
        syntax_trees
            .expressions
            .set_source_span(expression, site.operator_span);
        self.suffixes(
            syntax_trees,
            site.context,
            expression,
            input,
            site.source_start,
        )
    }

    /// Starts a call's argument list just after its `(`.
    fn begin_arguments(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        context: ExpressionContext,
        purpose: ArgumentsPurpose,
        input: Input<'tokens, 'source>,
        source_start: SourceSpan,
    ) -> StepResult<'tokens, 'source> {
        let frame = ArgumentsFrame {
            source_start,
            context,
            arguments: Vec::new(),
            purpose,
        };
        if !input.at_punctuation(PunctuationKind::RightParen)
            && !input.at_punctuation(PunctuationKind::Semicolon)
        {
            self.frames.push(Frame::Arguments(Box::new(frame)));
            return Ok(Step::Descend(Descent::Expression(context.value()), input));
        }
        self.finish_arguments(syntax_trees, frame, input)
    }

    fn finish_arguments(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        frame: ArgumentsFrame,
        input: Input<'tokens, 'source>,
    ) -> StepResult<'tokens, 'source> {
        let ((arguments, evidence_arguments, closing), input) =
            finish_argument_lanes(syntax_trees, frame.arguments, input)?;
        debug_assert_eq!(frame.source_start.source_id, closing.source_id);
        let source = SourceSpan::new(
            frame.source_start.source_id,
            Span::new(frame.source_start.span.start, closing.span.end),
        );
        match frame.purpose {
            ArgumentsPurpose::Call {
                callee,
                machine_arguments,
                context,
            } => {
                let expression = build_call_expression_handle(
                    syntax_trees,
                    callee,
                    machine_arguments,
                    arguments,
                    evidence_arguments,
                    source,
                )?;
                if let Some(qualifiers) = input.file_qualifiers {
                    qualifiers.mark_build_call(syntax_trees, expression);
                }
                self.suffixes(syntax_trees, context, expression, input, frame.source_start)
            }
            ArgumentsPurpose::AppliedRequirement {
                receiver,
                target,
                machine_arguments,
            } => {
                let call =
                    syntax_trees
                        .expressions
                        .insert(ExpressionNode::Call(TableCallExpression {
                            callee: ExpressionHandle::invalid(),
                            receiver,
                            target,
                            target_is_static: true,
                            machine_arguments,
                            arguments,
                            evidence_arguments,
                            operational_acknowledgement: Default::default(),
                        }));
                syntax_trees.expressions.set_source_span(call, source);
                Ok(Step::Value(call, input))
            }
        }
    }

    /// A bare type application can be a side of an equality. Parentheses may
    /// enclose that side; a call's arguments or an index start a separate operand.
    fn is_equality_operand(&self, mut rest: Input<'tokens, 'source>) -> bool {
        let equality_follows = |input: Input<'_, '_>| {
            input.at_punctuation(PunctuationKind::EqualEqual)
                || input.at_punctuation(PunctuationKind::ExclamationEqual)
        };
        for frame in self.frames.iter().rev() {
            if equality_follows(rest) {
                return true;
            }
            match frame {
                Frame::Chain { base, .. } if self.operators.len() > *base => {
                    return self.operators.last().is_some_and(|pending| {
                        matches!(
                            pending.operator,
                            BinaryOperator::Equal | BinaryOperator::NotEqual
                        )
                    });
                }
                Frame::Group if rest.at_punctuation(PunctuationKind::RightParen) => {
                    rest = rest
                        .take_punctuation(PunctuationKind::RightParen, ")")
                        .expect("group closer");
                }
                Frame::Arguments(_)
                | Frame::IndexStart(_)
                | Frame::IndexEnd { .. }
                | Frame::ArrayLiteral(_)
                | Frame::StructLiteral(_)
                | Frame::Match(_)
                | Frame::DestructureField(_) => return false,
                _ => {}
            }
        }
        equality_follows(rest)
    }

    fn primary(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        input: Input<'tokens, 'source>,
        context: ExpressionContext,
    ) -> StepResult<'tokens, 'source> {
        if context.allows_type_expression() && starts_lifetime_reference_type(input) {
            let start = input;
            let (reference, rest) = parse_type_reference_handle(syntax_trees, input)?;
            let expression = spanned(
                syntax_trees,
                ExpressionNode::TypeExpression(reference),
                start.source_span_until(rest),
            );
            return Ok(Step::Value(expression, rest));
        }
        if input.at_keyword(KeywordKind::True) {
            let source_span = input
                .tokens
                .first()
                .map(|token| input.source_span(token))
                .expect("recognized boolean literal has a source token");
            let input = input.take_keyword(KeywordKind::True, "true")?;
            let expression = spanned(syntax_trees, ExpressionNode::Boolean(true), source_span);
            return Ok(Step::Value(expression, input));
        }

        if input.at_keyword(KeywordKind::False) {
            let source_span = input
                .tokens
                .first()
                .map(|token| input.source_span(token))
                .expect("recognized boolean literal has a source token");
            let input = input.take_keyword(KeywordKind::False, "false")?;
            let expression = spanned(syntax_trees, ExpressionNode::Boolean(false), source_span);
            return Ok(Step::Value(expression, input));
        }

        if input.at_keyword(KeywordKind::SelfValue) {
            if context.allows_logical_subject() {
                let source_span =
                    input.source_span(input.tokens.first().expect("logical subject token"));
                let input = input.take_keyword(KeywordKind::SelfValue, "self")?;
                let member = syntax_trees
                    .expressions
                    .append_identifier_path_member(Identifier::new("self", source_span));
                let expression = spanned(
                    syntax_trees,
                    ExpressionNode::Name {
                        members: HandleSpan::from_parts(member, 1),
                        application: None,
                    },
                    source_span,
                );
                return Ok(Step::Value(expression, input));
            }
            return Err(input.error_here(
                "implicit `self` is retired; name the explicit parameter or domain subject",
            ));
        }

        if input.at_keyword(KeywordKind::Match) {
            let start = input;
            let input = input.take_keyword(KeywordKind::Match, "match")?;
            let subjectless = input.at_punctuation(PunctuationKind::LeftBrace);
            let state = Box::new(MatchFrame {
                start,
                subject: ExpressionHandle::invalid(),
                capture: Handle::invalid(),
                arms: Vec::new(),
                arm_start: start,
                phase: MatchPhase::Subject,
                subjectless,
            });
            // `match { a > b -> a, _ -> b }`: no subject; each arm tests a
            // condition over existing values (patterns.md, "Bare names in
            // dispatch arms").
            if subjectless {
                let input = input.take_punctuation(PunctuationKind::LeftBrace, "{")?;
                return self.match_arms(syntax_trees, state, input);
            }
            self.frames.push(Frame::Match(state));
            return Ok(Step::Descend(
                Descent::Expression(ExpressionContext::NoStructLiteral),
                input,
            ));
        }

        if input.at_contextual("zero_value") {
            let after_name = input.take_contextual("zero_value")?;
            if after_name.at_expression_arguments() {
                let after_separator =
                    after_name.take_punctuation(PunctuationKind::ColonColon, "::")?;
                let after_less = after_separator.take_punctuation(PunctuationKind::Less, "<")?;
                let (type_reference, rest) = parse_type_reference_handle(syntax_trees, after_less)?;
                let rest = rest.take_punctuation(PunctuationKind::Greater, ">")?;
                let rest = rest.take_punctuation(PunctuationKind::LeftParen, "(")?;
                let rest = rest.take_punctuation(PunctuationKind::RightParen, ")")?;
                return Ok(Step::Value(
                    syntax_trees
                        .expressions
                        .insert(ExpressionNode::ZeroValue(type_reference)),
                    rest,
                ));
            }
        }

        if input.tokens.first().is_some_and(|token| {
            matches!(
                token.kind,
                TokenKind::NumericLiteral(NumericLiteralKind::Integer(_))
            )
        }) {
            let source_span = input
                .tokens
                .first()
                .map(|token| input.source_span(token))
                .expect("recognized integer literal has a source token");
            let (literal, input) = input.take_integer_literal()?;
            let expression = spanned(syntax_trees, ExpressionNode::Integer(literal), source_span);
            return Ok(Step::Value(expression, input));
        }

        if input.tokens.first().is_some_and(|token| {
            matches!(
                token.kind,
                TokenKind::NumericLiteral(NumericLiteralKind::Float(_))
            )
        }) {
            let source_span = input.current_source_span();
            let (value, input) = input.take_float_text()?;
            let expression = spanned(syntax_trees, ExpressionNode::Float(value), source_span);
            return Ok(Step::Value(expression, input));
        }

        if input.at_contextual("utf16") && input.at_contextual_then_string("utf16") {
            let start = input;
            let input = input.take_contextual("utf16")?;
            let (value, input) = input.take_string()?;
            let units: Vec<_> = value
                .encode_utf16()
                .map(|unit| {
                    syntax_trees.expressions.insert(ExpressionNode::Integer(
                        IntegerLiteral::from_value(i64::from(unit)),
                    ))
                })
                .collect();
            let units = syntax_trees.expressions.insert_expression_handles(units);
            let expression = syntax_trees
                .expressions
                .insert(ExpressionNode::ArrayLiteral(units));
            syntax_trees
                .expressions
                .set_source_span(expression, start.source_span_until(input));
            return Ok(Step::Value(expression, input));
        }

        if input
            .tokens
            .first()
            .is_some_and(|token| token.kind == TokenKind::StringLiteral)
        {
            let span = input.current_source_span();
            let (value, input) = input.take_string_bytes()?;
            let expression = syntax_trees.expressions.insert(ExpressionNode::String(value));
            syntax_trees.expressions.set_source_span(expression, span);
            return Ok(Step::Value(expression, input));
        }

        if input.at_punctuation(PunctuationKind::LeftParen) {
            let input = input.take_punctuation(PunctuationKind::LeftParen, "(")?;
            self.frames.push(Frame::Group);
            return Ok(Step::Descend(Descent::Expression(context.grouped()), input));
        }

        if input.at_punctuation(PunctuationKind::LeftBracket) {
            if context.allows_type_expression() && starts_fixed_array_type(input) {
                let start = input;
                let (type_reference, input) = parse_type_reference_handle(syntax_trees, input)?;
                let expression = syntax_trees
                    .expressions
                    .insert(ExpressionNode::TypeExpression(type_reference));
                syntax_trees
                    .expressions
                    .set_source_span(expression, start.source_span_until(input));
                return Ok(Step::Value(expression, input));
            }
            let start = input;
            let input = input.take_punctuation(PunctuationKind::LeftBracket, "[")?;
            if input.at_punctuation(PunctuationKind::RightBracket) {
                return finish_array_literal(syntax_trees, start, Vec::new(), input);
            }
            self.frames
                .push(Frame::ArrayLiteral(Box::new(ArrayLiteralFrame {
                    start,
                    values: Vec::new(),
                })));
            return Ok(Step::Descend(
                Descent::Expression(ExpressionContext::Default),
                input,
            ));
        }

        if context.allows_struct_literal() && input.at_contextual("spawn") {
            let after_spawn = input.take_contextual("spawn")?;
            if after_spawn.at_punctuation(PunctuationKind::LeftBrace) {
                return Err(input.error_here(
                    "`spawn { ... }` is retired: start an ordinary named machine through an \
                 admitted task-runtime capability (`runtime.start::<Worker::run>(...)`) and \
                 keep the returned linear `Task<T>`",
                ));
            }
        }

        if input.at_path_head() {
            let start = input;
            if let Some((path, rest)) = try_uninvoked_application(syntax_trees, start, None) {
                if context.allows_struct_literal()
                    && rest.at_punctuation(PunctuationKind::LeftBrace)
                {
                    let constructor = path
                        .selected_name(syntax_trees)
                        .expect("a parsed constructor has a path");
                    let application = syntax_trees
                        .type_references
                        .insert(TypeReferenceNode::ConstructorCarrier(path));
                    return self.begin_struct_literal(
                        syntax_trees,
                        context,
                        rest,
                        constructor,
                        application,
                    );
                }
                let mut members = HandleSpan::empty();
                for member in path.path {
                    syntax_trees
                        .expressions
                        .append_identifier_path_member_to_span(&mut members, member);
                }
                let expression = syntax_trees.expressions.insert(ExpressionNode::Name {
                    members,
                    application: path.application,
                });
                syntax_trees
                    .expressions
                    .set_source_span(expression, start.source_span_until(rest));
                return Ok(Step::Value(expression, rest));
            }
            if let Some((application, rest)) = try_applied_requirement_head(syntax_trees, start) {
                let receiver = syntax_trees
                    .expressions
                    .insert(ExpressionNode::TypeExpression(application));
                syntax_trees
                    .expressions
                    .set_source_span(receiver, start.source_span_until(rest));
                let rest = rest.take_punctuation(PunctuationKind::ColonColon, "::")?;
                let (target, rest) = rest.take_identifier()?;
                let (machine_arguments, rest) =
                    match try_parse_static_machine_arguments(syntax_trees, rest)? {
                        Some((machine_arguments, rest)) => (machine_arguments, rest),
                        None => (Box::default(), rest),
                    };
                let rest = rest.take_punctuation(PunctuationKind::LeftParen, "(")?;
                return self.begin_arguments(
                    syntax_trees,
                    ExpressionContext::Default,
                    ArgumentsPurpose::AppliedRequirement {
                        receiver,
                        target,
                        machine_arguments,
                    },
                    rest,
                    start.current_source_span(),
                );
            }
            let (path, input) = parse_path_handle_span(input, |member| {
                syntax_trees
                    .expressions
                    .append_identifier_path_member(member)
            })?;

            if context.allows_type_expression()
                && input.at_punctuation(PunctuationKind::Less)
                && let Some((type_reference, rest)) = try_generic_type_operand(
                    syntax_trees,
                    start,
                    !context.allows_struct_literal(),
                    |rest| self.is_equality_operand(rest),
                )
            {
                let expression = syntax_trees
                    .expressions
                    .insert(ExpressionNode::TypeExpression(type_reference));
                syntax_trees
                    .expressions
                    .set_source_span(expression, start.source_span_until(rest));
                return Ok(Step::Value(expression, rest));
            }

            if context.allows_struct_literal() && input.at_punctuation(PunctuationKind::LeftBrace) {
                let members = syntax_trees.expressions.identifier_path_members(path);
                let constructor = Identifier::new(
                    members.joined_path_in(syntax_trees),
                    start.source_span_until(input),
                );
                return self.begin_struct_literal(
                    syntax_trees,
                    context,
                    input,
                    constructor,
                    TypeReferenceHandle::invalid(),
                );
            }

            let expression = syntax_trees.expressions.insert(ExpressionNode::Name {
                members: path,
                application: None,
            });
            syntax_trees
                .expressions
                .set_source_span(expression, start.source_span_until(input));
            return Ok(Step::Value(expression, input));
        }

        Err(input.error_here("expected expression"))
    }

    fn begin_struct_literal(
        &mut self,
        syntax: &mut SyntaxTrees,
        context: ExpressionContext,
        start: Input<'tokens, 'source>,
        constructor_name: Identifier,
        application_type: TypeReferenceHandle,
    ) -> StepResult<'tokens, 'source> {
        let input = start.take_punctuation(PunctuationKind::LeftBrace, "{")?;
        self.struct_literal_fields(
            syntax,
            Box::new(StructLiteralFrame {
                start,
                constructor_name,
                application_type,
                context,
                fields: Vec::new(),
                name: None,
            }),
            input,
        )
    }

    /// The next `name: value` field of a struct literal, or its closing `}`.
    fn struct_literal_fields(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        mut frame: Box<StructLiteralFrame<'tokens, 'source>>,
        input: Input<'tokens, 'source>,
    ) -> StepResult<'tokens, 'source> {
        // The marker is not a field or a spread operand. Finish this literal
        // here, leaving nested literals to account for their own omissions.
        let (zero_omitted_fields, input) = if input.at_punctuation(PunctuationKind::DotDot) {
            let input = input.take_punctuation(PunctuationKind::DotDot, "..")?;
            let input = if input.at_punctuation(PunctuationKind::Comma) {
                input.take_punctuation(PunctuationKind::Comma, ",")?
            } else {
                input
            };
            if !input.at_punctuation(PunctuationKind::RightBrace) {
                return Err(
                    input.error_here("field omission marker must be final and has no operand")
                );
            }
            (true, input)
        } else {
            (false, input)
        };
        if !input.at_punctuation(PunctuationKind::RightBrace) {
            let (name, rest) = input.take_identifier()?;
            let input = rest.take_punctuation(PunctuationKind::Colon, ":")?;
            frame.name = Some(name);
            let context = frame.context.value();
            self.frames.push(Frame::StructLiteral(frame));
            return Ok(Step::Descend(Descent::Expression(context), input));
        }
        let StructLiteralFrame {
            start,
            constructor_name,
            application_type,
            fields,
            ..
        } = *frame;
        let type_name_span = constructor_name.source_span();
        let input = input.take_punctuation(PunctuationKind::RightBrace, "}")?;
        let fields = syntax_trees.expressions.insert_struct_fields(fields);
        let expression = syntax_trees
            .expressions
            .insert(ExpressionNode::StructLiteral(TableStructLiteral {
                zero_omitted_fields,
                application_type,
                constructor_name,
                fields,
            }));
        let literal_tail_span = start.source_span_until(input);
        debug_assert_eq!(type_name_span.source_id, literal_tail_span.source_id);
        syntax_trees.expressions.set_source_span(
            expression,
            SourceSpan::new(
                type_name_span.source_id,
                Span::new(type_name_span.span.start, literal_tail_span.span.end),
            ),
        );
        Ok(Step::Value(expression, input))
    }

    fn match_value(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        mut state: Box<MatchFrame<'tokens, 'source>>,
        value: ExpressionHandle,
        input: Input<'tokens, 'source>,
    ) -> StepResult<'tokens, 'source> {
        match std::mem::replace(&mut state.phase, MatchPhase::Subject) {
            MatchPhase::Subject => {
                state.subject = value;
                let input = input.take_punctuation(PunctuationKind::LeftBrace, "{")?;
                self.match_arms(syntax_trees, state, input)
            }
            MatchPhase::PatternHead => {
                let head = value;
                if !input.at_punctuation(PunctuationKind::LeftBrace)
                    || !matches!(
                        syntax_trees.expressions.expression(head),
                        ExpressionNode::Name { .. }
                    )
                {
                    if crate::patterns::bindings::bare_binding(syntax_trees, head).is_some()
                        && state
                            .arm_start
                            .tokens
                            .first()
                            .is_some_and(|token| token.kind == tokens::TokenKind::Identifier)
                    {
                        let pattern = TableDestructurePattern {
                            subject_binding: head,
                            has_rest: true,
                            ..Default::default()
                        };
                        if input.at_keyword(KeywordKind::If) {
                            let input = input.take_keyword(KeywordKind::If, "if")?;
                            state.phase = MatchPhase::Guard { pattern };
                            self.frames.push(Frame::Match(state));
                            return Ok(Step::Descend(
                                Descent::Expression(ExpressionContext::NoStructLiteral),
                                input,
                            ));
                        }
                        return self.match_after_pattern(
                            syntax_trees,
                            state,
                            MatchPattern::Destructure(pattern),
                            input,
                        );
                    }
                    return self.match_after_pattern(
                        syntax_trees,
                        state,
                        MatchPattern::Value(head),
                        input,
                    );
                }
                state.phase = MatchPhase::PatternFields { head };
                self.frames.push(Frame::Match(state));
                Ok(Step::Descend(Descent::DestructureFields, input))
            }
            MatchPhase::Guard { mut pattern } => {
                pattern.guard = value;
                self.match_after_pattern(
                    syntax_trees,
                    state,
                    MatchPattern::Destructure(pattern),
                    input,
                )
            }
            MatchPhase::Value { pattern } => {
                self.match_arm(syntax_trees, state, pattern, value, input)
            }
            MatchPhase::Condition => {
                self.match_after_pattern(syntax_trees, state, MatchPattern::Guard(value), input)
            }
            MatchPhase::PatternFields { .. } => {
                unreachable!("a match pattern's fields return through `match_after_fields`")
            }
        }
    }

    /// The next arm of a match, or its closing `}`.
    fn match_arms(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        mut state: Box<MatchFrame<'tokens, 'source>>,
        input: Input<'tokens, 'source>,
    ) -> StepResult<'tokens, 'source> {
        if !input.at_punctuation(PunctuationKind::RightBrace) {
            state.arm_start = input;
            if input.at_contextual("_") {
                let rest = input.take_contextual("_")?;
                return self.match_after_pattern(syntax_trees, state, MatchPattern::Wildcard, rest);
            }
            if state.subjectless {
                state.phase = MatchPhase::Condition;
                self.frames.push(Frame::Match(state));
                return Ok(Step::Descend(
                    Descent::Expression(ExpressionContext::NoStructLiteral),
                    input,
                ));
            }
            if crate::patterns::positional::starts_positional_arm(input) {
                let (positional, rest) =
                    crate::patterns::positional::parse_positional_pattern(syntax_trees, input)?;
                state.phase = MatchPhase::PatternFields {
                    head: ExpressionHandle::invalid(),
                };
                return self.match_after_fields(
                    syntax_trees,
                    state,
                    DestructureFields {
                        fields: positional.rows,
                        has_rest: positional.has_rest,
                        proof_selectors: Vec::new(),
                    },
                    rest,
                );
            }
            state.phase = MatchPhase::PatternHead;
            self.frames.push(Frame::Match(state));
            return Ok(Step::Descend(
                Descent::Expression(ExpressionContext::NoStructLiteral),
                input,
            ));
        }
        let MatchFrame {
            start,
            subject,
            capture,
            arms,
            ..
        } = *state;
        let input = input.take_punctuation(PunctuationKind::RightBrace, "}")?;
        if arms.is_empty() {
            return Err(input.error_here("match expression must have at least one arm"));
        }
        let arms = syntax_trees.expressions.insert_match_arms(arms);
        let expression =
            syntax_trees
                .expressions
                .insert(ExpressionNode::Match(TableMatchExpression {
                    subject,
                    capture,
                    arms,
                }));
        syntax_trees
            .expressions
            .set_source_span(expression, start.source_span_until(input));
        Ok(Step::Value(expression, input))
    }

    fn match_after_fields(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        mut state: Box<MatchFrame<'tokens, 'source>>,
        fields: DestructureFields,
        rest: Input<'tokens, 'source>,
    ) -> StepResult<'tokens, 'source> {
        let MatchPhase::PatternFields { head } =
            std::mem::replace(&mut state.phase, MatchPhase::Subject)
        else {
            unreachable!("destructure fields return to a pattern head");
        };
        let application_type = if let Some(path) = syntax_trees.expressions.applied_name(head) {
            let (members, carrier) =
                crate::patterns::bindings::retain_applied_head(syntax_trees, path);
            syntax_trees.expressions.replace_expression(
                head,
                ExpressionNode::Name {
                    members,
                    application: None,
                },
            );
            carrier
        } else {
            Default::default()
        };
        let fields_span = syntax_trees.expressions.insert_match_fields(fields.fields);
        let proof_selectors = syntax_trees
            .statements
            .insert_outcome_proof_selectors(fields.proof_selectors);
        let pattern = TableDestructurePattern {
            subject_binding: Default::default(),
            application_type,
            head,
            fields: fields_span,
            has_rest: fields.has_rest,
            guard: ExpressionHandle::invalid(),
            proof_selectors,
        };
        if rest.at_keyword(KeywordKind::If) {
            let rest = rest.take_keyword(KeywordKind::If, "if")?;
            state.phase = MatchPhase::Guard { pattern };
            self.frames.push(Frame::Match(state));
            return Ok(Step::Descend(
                Descent::Expression(ExpressionContext::NoStructLiteral),
                rest,
            ));
        }
        self.match_after_pattern(
            syntax_trees,
            state,
            MatchPattern::Destructure(pattern),
            rest,
        )
    }

    fn match_after_pattern(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        mut state: Box<MatchFrame<'tokens, 'source>>,
        pattern: MatchPattern,
        rest: Input<'tokens, 'source>,
    ) -> StepResult<'tokens, 'source> {
        let rest = rest.take_punctuation(PunctuationKind::Arrow, "->")?;
        // A `{` after the arrow opens a block value; no expression starts
        // with `{`, since a record literal starts with its type's name.
        if rest.at_punctuation(PunctuationKind::LeftBrace) {
            let (block, rest) = crate::statements::sequence::parse_block_value(syntax_trees, rest)?;
            return self.match_arm(syntax_trees, state, pattern, block, rest);
        }
        state.phase = MatchPhase::Value { pattern };
        self.frames.push(Frame::Match(state));
        Ok(Step::Descend(
            Descent::Expression(ExpressionContext::Default),
            rest,
        ))
    }

    fn match_arm(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        mut state: Box<MatchFrame<'tokens, 'source>>,
        mut pattern: MatchPattern,
        mut value: ExpressionHandle,
        rest: Input<'tokens, 'source>,
    ) -> StepResult<'tokens, 'source> {
        let arm_start = state.arm_start;
        let subject = state.subject;
        if let MatchPattern::Destructure(destructure) = &mut pattern {
            if !state.capture.is_valid() {
                state.capture = syntax_trees.expressions.insert_match_subject(subject);
            }
            let capture = state.capture;
            let mut bindings = syntax_trees
                .expressions
                .match_fields(destructure.fields)
                .iter()
                .filter_map(|field| {
                    let MatchFieldAction::Bind(binding) = &field.action else {
                        return None;
                    };
                    Some(DestructureBinding {
                        component: field.component,
                        binding: binding.clone(),
                        member: Some(field.member.clone()),
                        position: match field.selector {
                            language_core::PatternSelector::Position(position) => Some(position),
                            _ => None,
                        },
                        case_variant: None,
                    })
                })
                .collect::<Vec<_>>();
            if let Some(binding) =
                crate::patterns::bindings::bare_binding(syntax_trees, destructure.subject_binding)
            {
                bindings.push(DestructureBinding {
                    binding,
                    member: None,
                    position: None,
                    component: Default::default(),
                    case_variant: None,
                });
            }
            for (position, binding) in bindings.iter().enumerate() {
                if bindings[..position].iter().any(|prior| {
                    prior.binding.as_str(syntax_trees) == binding.binding.as_str(syntax_trees)
                }) || syntax_trees
                    .statements
                    .outcome_proof_selectors(destructure.proof_selectors)
                    .iter()
                    .any(|selector| {
                        selector.binding.as_str(syntax_trees)
                            == binding.binding.as_str(syntax_trees)
                    })
                {
                    return Err(arm_start.error_here(format!(
                        "pattern binding `{}` is introduced more than once in this arm",
                        binding.binding.as_str(syntax_trees)
                    )));
                }
            }
            let saved = syntax_trees
                .expressions
                .insert(ExpressionNode::SavedSubject(TableSavedSubject {
                    component: Default::default(),
                    capture,
                    pattern_head: destructure.head,
                }));
            let source_span = syntax_trees.expressions.source_span(subject);
            syntax_trees.expressions.set_source_span(saved, source_span);
            value = rewrite_destructure_guard_expression(syntax_trees, value, saved, &bindings);
            if destructure.guard.is_valid() {
                destructure.guard = rewrite_destructure_guard_expression(
                    syntax_trees,
                    destructure.guard,
                    saved,
                    &bindings,
                );
            }
        }
        state.arms.push(TableMatchArm {
            pattern,
            value,
            source_span: arm_start.source_span_until(rest),
        });
        self.match_arms(syntax_trees, state, rest.after_dispatch_arm()?)
    }

    /// The fields of a destructure pattern after its `{`: `member`,
    /// `member as binding`, `member: value` and `..`, then outcome proof
    /// selectors after `;`. `after_field` is set when a field was just
    /// finished and its separating comma has not been read yet.
    fn destructure_fields(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        mut state: DestructureFieldsState,
        mut input: Input<'tokens, 'source>,
        mut after_field: bool,
    ) -> StepResult<'tokens, 'source> {
        loop {
            if after_field {
                if input.at_punctuation(PunctuationKind::Comma) {
                    input = input.take_punctuation(PunctuationKind::Comma, ",")?;
                } else {
                    break;
                }
            }
            after_field = true;
            if input.at_punctuation(PunctuationKind::RightBrace)
                || input.at_punctuation(PunctuationKind::Semicolon)
            {
                break;
            }
            if input.at_punctuation(PunctuationKind::DotDot) {
                state.has_rest = true;
                input = input.take_punctuation(PunctuationKind::DotDot, "..")?;
                continue;
            }
            let field_start = input;
            let (member, rest) = input.take_identifier()?;
            let (action, rest) = if rest.at_punctuation(PunctuationKind::Colon) {
                let rest = rest.take_punctuation(PunctuationKind::Colon, ":")?;
                self.frames
                    .push(Frame::DestructureField(Box::new(DestructureFieldFrame {
                        state,
                        member,
                        field_start,
                    })));
                return Ok(Step::Descend(
                    Descent::Expression(ExpressionContext::NoStructLiteral),
                    rest,
                ));
            } else if rest.at_keyword(KeywordKind::As) {
                let rest = rest.take_keyword(KeywordKind::As, "as")?;
                if rest.at_contextual("_") {
                    (MatchFieldAction::Waive, rest.take_contextual("_")?)
                } else {
                    let (binding, rest) = rest.take_identifier()?;
                    (MatchFieldAction::Bind(binding), rest)
                }
            } else {
                (MatchFieldAction::Bind(member.clone()), rest)
            };
            push_destructure_field(syntax_trees, &mut state, field_start, member, action)?;
            input = rest;
        }

        let mut proof_selectors = Vec::<TableOutcomeProofSelector>::new();
        if input.at_punctuation(PunctuationKind::Semicolon) {
            input = input.take_punctuation(PunctuationKind::Semicolon, ";")?;
            while !input.at_punctuation(PunctuationKind::RightBrace) {
                let (output_field, rest) = input.take_identifier()?;
                let (binding, rest) = if rest.at_punctuation(PunctuationKind::Colon) {
                    let rest = rest.take_punctuation(PunctuationKind::Colon, ":")?;
                    rest.take_identifier()?
                } else {
                    (output_field.clone(), rest)
                };
                if proof_selectors.iter().any(|selector| {
                    selector.output_field.as_str(syntax_trees) == output_field.as_str(syntax_trees)
                }) {
                    return Err(input.error_here(format!(
                        "outcome proof selector `{}` is bound more than once in this arm",
                        output_field.as_str(syntax_trees)
                    )));
                }
                if binding.as_str(syntax_trees) == "_" {
                    return Err(input.error_here(
                        "omit an outcome proof selector instead of binding it to `_`",
                    ));
                }
                if proof_selectors.iter().any(|selector| {
                    selector.binding.as_str(syntax_trees) == binding.as_str(syntax_trees)
                }) {
                    return Err(input.error_here(format!(
                        "outcome evidence term `{}` is bound more than once in this arm",
                        binding.as_str(syntax_trees)
                    )));
                }
                proof_selectors.push(TableOutcomeProofSelector {
                    output_field,
                    binding,
                });
                input = rest;
                if input.at_punctuation(PunctuationKind::Comma) {
                    input = input.take_punctuation(PunctuationKind::Comma, ",")?;
                } else {
                    break;
                }
            }
        }
        let input = input.take_punctuation(PunctuationKind::RightBrace, "}")?;
        Ok(Step::Fields(
            DestructureFields {
                fields: state.fields,
                has_rest: state.has_rest,
                proof_selectors,
            },
            input,
        ))
    }
}

fn push_destructure_field(
    syntax_trees: &SyntaxTrees,
    state: &mut DestructureFieldsState,
    field_start: Input<'_, '_>,
    member: Identifier,
    action: MatchFieldAction,
) -> Result<(), ParseError> {
    let component = if member.as_str(syntax_trees) == "case" {
        if matches!(action, MatchFieldAction::Equal(_)) {
            return Err(field_start.error_here(
                "the case component is bound with `case as name` or waived with `case as _`",
            ));
        }
        language_core::PatternComponent::Case
    } else {
        language_core::PatternComponent::Fields
    };
    state.fields.push(TableMatchField {
        member,
        component,
        selector: language_core::PatternSelector::Name,
        action,
    });
    Ok(())
}

fn finish_array_literal<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    start: Input<'tokens, 'source>,
    values: Vec<ExpressionHandle>,
    input: Input<'tokens, 'source>,
) -> StepResult<'tokens, 'source> {
    let input = input.take_punctuation(PunctuationKind::RightBracket, "]")?;
    let values = syntax_trees.expressions.insert_expression_handles(values);
    let expression = syntax_trees
        .expressions
        .insert(ExpressionNode::ArrayLiteral(values));
    syntax_trees
        .expressions
        .set_source_span(expression, start.source_span_until(input));
    Ok(Step::Value(expression, input))
}
