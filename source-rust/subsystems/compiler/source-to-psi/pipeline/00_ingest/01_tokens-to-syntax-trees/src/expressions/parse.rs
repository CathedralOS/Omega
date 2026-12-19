// We run the expression grammar as a loop over an explicit heap-backed frame
// stack (`Machine`) rather than Rust call-stack recursion, so deeply nested
// expressions cannot overflow the host thread stack. Nested expression and
// constant-integer entries still charge the parser's nesting budget through
// `Input::deepen` (whose `MAX_NESTING_DEPTH` also applies to type references).
//
// Each grammar rule that needs a nested expression pushes a `Frame` recording
// where it stopped and returns `Step::Descend`. When that nested expression
// completes, the loop pops the top frame and hands it the handle via
// `Step::Value`, resuming at the exact point a recursive parser would have
// returned. Because rules run their steps, arena inserts, and checks in the
// same order as the recursive grammar, the syntax tables and the first reported
// error stay identical. `with_machine` borrows `FileContext::expression` for
// the duration of a top-level call and debug-asserts every scratch stack is
// empty before putting it back.

// Rules that leave the expression grammar — type references, static argument
// lists, and constant-integer probes — re-enter through
// `parse_expression_handle_in`, where each entry runs its own `Machine` loop
// (taking an empty default machine if the file's primary one is currently
// checked out).

use crate::errors::parse_error::ParseError;
use crate::expressions::context::ExpressionContext;
use crate::expressions::membership::extend_membership;
use crate::expressions::operators::{
    EQUALITY_PRECEDENCE, SHIFT_PRECEDENCE, UnaryPrefix, apply_unary_prefix,
    insert_binary_expression, lookup_arithmetic_operator, lookup_logical_operator,
    punctuation_label, take_right_shift_policy, take_unary_prefix,
};
use crate::expressions::postfix::{
    StaticCallArguments, build_call_expression_handle, finish_argument_lanes, parse_cast_suffix,
    parse_member_suffix, range_separator, take_range_separator, try_parse_static_machine_arguments,
};
use crate::expressions::primary::{
    RequirementHead, applied_requirement_member, spanned, starts_fixed_array_type,
    starts_lifetime_reference_type, try_applied_requirement_head, try_generic_type_operand,
    try_uninvoked_application,
};
use crate::patterns::bindings::{BoundField, rewrite_row_bindings};
use crate::patterns::fields::DestructureFields;
use crate::patterns::rows::parse_dispatch_row;
use crate::token_input::cursor::{Input, ParseResult, parse_path_handle_span};
use crate::types::references::parse_type_reference_handle;
use arena::{Handle, HandleSpan};
use numeric_literals::IntegerLiteral;
use numerics::arithmetic::ArithmeticDomain;
use source_text::{SourceSpan, Span};
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, MatchFieldAction, MatchSubjectCapture,
    TableCallExpression, TableIndexedExpression, TableMatchArm, TableMatchExpression,
    TableMatchField, TableRangeExpression, TableStructLiteral, TableStructLiteralField,
};
use syntax_trees::identifier::Identifier;
use syntax_trees::statement::{DispatchPattern, TableOutcomeProofSelector};
use syntax_trees::types::{TypeReferenceHandle, TypeReferenceNode};
use tokens::{KeywordKind, PunctuationKind};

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
    DestructureFields,
}

pub(crate) enum Parsed {
    Expression(ExpressionHandle),
    DestructureFields(DestructureFields),
}

fn with_machine<'tokens, 'source, Output>(
    input: Input<'tokens, 'source>,
    parse: impl FnOnce(&mut Machine<'tokens, 'source>) -> ParseResult<'tokens, 'source, Output>,
) -> ParseResult<'tokens, 'source, Output> {
    let mut machine = input
        .file
        .map(|file| file.expression.take())
        .unwrap_or_default();
    let result = parse(&mut machine)?;
    if let Some(file) = input.file {
        debug_assert!(machine.operators.is_empty() && machine.prefixes.is_empty());
        debug_assert!(machine.pending_subjects.is_empty() && machine.pending_arms.is_empty());
        debug_assert!(machine.pending_patterns.is_empty() && machine.pending_fields.is_empty());
        debug_assert!(
            machine.pending_match_fields.is_empty() && machine.pending_bindings.is_empty()
        );
        debug_assert!(machine.pending_values.is_empty() && machine.pending_calls.is_empty());
        file.expression.set(machine);
    }
    Ok(result)
}

pub(crate) fn run<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    goal: Goal,
) -> ParseResult<'tokens, 'source, Parsed> {
    let outer_call_depth = input.call_depth();
    let input = input.deepen_call()?;
    let (parsed, rest) = with_machine(input, |machine| {
        run_with_machine(machine, syntax_trees, input, goal)
    })?;
    Ok((parsed, rest.with_call_depth(outer_call_depth)))
}

// Type applications and lexicographic measures allow an empty list.
// Only lexicographic measures allow a trailing comma.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ListKind {
    Subject,
    Tuple,
    Computed,
    Lexicographic,
    TypeApplication,
}

// Nested calls and arrays finish above the preceding operands. Keep the
// final value local so a single operand needs no pending storage.
pub(crate) fn parse_expression_list<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    kind: ListKind,
) -> ParseResult<'tokens, 'source, HandleSpan<ExpressionHandle>> {
    let (mut input, context) = match kind {
        ListKind::Subject => (input, ExpressionContext::NoStructLiteralOrMembership),
        ListKind::Tuple => (
            input.take_punctuation(PunctuationKind::LeftParen, "(")?,
            ExpressionContext::NoStructLiteral,
        ),
        ListKind::TypeApplication => (
            input.take_punctuation(PunctuationKind::LeftParen, "(")?,
            ExpressionContext::Default,
        ),
        ListKind::Computed | ListKind::Lexicographic => (
            input.take_punctuation(PunctuationKind::LeftBrace, "{")?,
            ExpressionContext::Default,
        ),
    };
    match kind {
        ListKind::Lexicographic if input.at_punctuation(PunctuationKind::RightBrace) => {
            return Ok((
                HandleSpan::empty(),
                input.take_punctuation(PunctuationKind::RightBrace, "}")?,
            ));
        }
        ListKind::TypeApplication if input.at_punctuation(PunctuationKind::RightParen) => {
            return Ok((
                HandleSpan::empty(),
                input.take_punctuation(PunctuationKind::RightParen, ")")?,
            ));
        }
        ListKind::Subject
        | ListKind::Tuple
        | ListKind::Computed
        | ListKind::Lexicographic
        | ListKind::TypeApplication => {}
    }
    with_machine(input, |machine| {
        loop {
            let (Parsed::Expression(value), mut rest) =
                run_with_machine(machine, syntax_trees, input, Goal::Expression(context))?
            else {
                unreachable!("an expression list contains only expressions");
            };
            if matches!(
                kind,
                ListKind::Tuple | ListKind::TypeApplication | ListKind::Lexicographic
            ) && let Some(next) = rest.take_comma()?
            {
                if kind != ListKind::Lexicographic
                    || !next.at_punctuation(PunctuationKind::RightBrace)
                {
                    machine.pending_values.push(value);
                    input = next;
                    continue;
                }
                rest = next;
            }
            let rest = match kind {
                ListKind::Subject => rest,
                ListKind::Tuple | ListKind::TypeApplication => {
                    rest.take_punctuation(PunctuationKind::RightParen, ")")?
                }
                ListKind::Computed | ListKind::Lexicographic => {
                    rest.take_punctuation(PunctuationKind::RightBrace, "}")?
                }
            };
            let handles = syntax_trees
                .expressions
                .insert_expression_handles(machine.pending_values.drain(..).chain([value]));
            return Ok((handles, rest));
        }
    })
}

fn run_with_machine<'tokens, 'source>(
    machine: &mut Machine<'tokens, 'source>,
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    goal: Goal,
) -> ParseResult<'tokens, 'source, Parsed> {
    let descent = match goal {
        Goal::Expression(context) => Descent::Expression(context),
        Goal::ConstInteger => Descent::ConstInteger,
        Goal::DestructureFields => Descent::DestructureFields,
    };
    let mut step = Step::Descend(descent, input);
    loop {
        step = match step {
            Step::Descend(descent, input) => machine.descend(syntax_trees, descent, input)?,
            Step::Value(value, input) => match machine.frames.pop() {
                None => break Ok((Parsed::Expression(value), input)),
                Some(frame) => machine.resume(syntax_trees, frame, value, input)?,
            },
            Step::Fields(fields, input) => match machine.frames.pop() {
                None => break Ok((Parsed::DestructureFields(fields), input)),
                Some(_) => unreachable!("a field-list parse returns to its caller"),
            },
        };
    }
}

fn run_expression<'tokens, 'source>(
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
    Unary(ExpressionContext),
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
    precedence: u8, // Higher binds tighter; compared only within the same `ChainKind`.
    span: SourceSpan,
    policy: ArithmeticDomain,
}

enum Frame {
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
    Arguments(ExpressionContext),
    IndexStart(IndexSite),
    IndexEnd {
        site: IndexSite,
        start: ExpressionHandle,
        end_inclusive: bool,
    },
    Group,
    ArrayLiteral {
        byte_start: usize,
        value_base: usize,
    },
    StructLiteral(StructLiteralFrame),
    Match(MatchFrame),
    DestructureField(Identifier),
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
    value_base: usize,
    purpose: ArgumentsPurpose,
}

enum ArgumentsPurpose {
    /// A postfix call on the operand parsed so far.
    Call {
        callee: ExpressionHandle,
        machine_arguments: StaticCallArguments,
        context: PostfixContext,
    },
    /// `Requirement::<...>::operation(...)` written as a primary operand.
    AppliedRequirement {
        receiver: ExpressionHandle,
        target: Identifier,
        machine_arguments: StaticCallArguments,
    },
}

struct StructLiteralFrame {
    constructor_name: Identifier,
    application_type: TypeReferenceHandle, // Invalid for plain constructors; `ConstructorCarrier` for generic ones.
    context: ExpressionContext,
    field_base: usize, // Suffix start in `Machine::pending_fields` owned by this literal.
}

// Save token positions so the match fits on the shared stack. The returning
// cursor supplies the stream needed to finish both spans.
struct MatchFrame {
    match_start_token: u32,
    subject_base: usize, // Suffix start in `Machine::pending_subjects`.
    tuple: bool,         // True when `match (a, b)` opened a multi-subject tuple header.
    pattern_base: usize, // Suffix start in `Machine::pending_patterns` for the current arm.
    binding_base: usize, // Suffix start in `Machine::pending_bindings` for the current arm.
    arm_base: usize,     // Suffix start in `Machine::pending_arms`.
    arm_start_token: u32,
    phase: MatchPhase,
}

enum MatchPhase {
    Subject,
    Condition,
    Value(ExpressionHandle),
}

#[derive(Default)]
pub(crate) struct Machine<'tokens, 'source> {
    frames: Vec<Frame>,
    operators: Vec<PendingOperator>,
    prefixes: Vec<UnaryPrefix<'tokens, 'source>>,
    // Calls and arrays share a stack of handles. Closing a list publishes
    // only its suffix. Keep large call records off the common frame stack.
    pending_values: Vec<ExpressionHandle>,
    pending_calls: Vec<ArgumentsFrame>,
    // An unfinished field stays below any fields of its nested initializer.
    pending_fields: Vec<TableStructLiteralField>,
    // DestructureFields is a root goal. Nested dispatches enter their own
    // machine, so this list stays private until the last equality completes.
    pending_match_fields: Vec<TableMatchField>,
    match_has_rest: bool,
    // A nested match drains only its own suffix into the syntax arenas.
    // The enclosing match keeps its partial rows and subjects in place.
    pending_subjects: Vec<Handle<MatchSubjectCapture>>,
    pending_patterns: Vec<DispatchPattern>,
    pending_bindings: Vec<BoundField>,
    pending_arms: Vec<TableMatchArm>,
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
                if context.allows_membership() {
                    self.frames.push(Frame::Membership { context });
                }
                self.push_chain(ChainKind::Arithmetic, context);
                self.descend_unary(syntax_trees, context, input)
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
                self.descend_unary(syntax_trees, context, input)
            }
            Descent::Membership(context) => {
                if context.allows_membership() {
                    self.frames.push(Frame::Membership { context });
                }
                self.push_chain(ChainKind::Arithmetic, context);
                self.descend_unary(syntax_trees, context, input)
            }
            Descent::Unary(context) => self.descend_unary(syntax_trees, context, input),
            Descent::DestructureFields => {
                let input = input.take_punctuation(PunctuationKind::LeftBrace, "{")?;
                self.match_has_rest = false;
                self.destructure_fields(syntax_trees, input, false)
            }
        }
    }

    fn descend_unary(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        context: ExpressionContext,
        input: Input<'tokens, 'source>,
    ) -> StepResult<'tokens, 'source> {
        let prefix_start = input;
        let Some((first, mut input)) = take_unary_prefix(input, context)? else {
            return self.descend_postfix(
                syntax_trees,
                PostfixContext {
                    expression: context,
                    stage: SuffixStage::AfterPrefixes,
                },
                input,
            );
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
        self.descend_postfix(
            syntax_trees,
            PostfixContext {
                expression: context,
                stage: SuffixStage::BeforePrefixes,
            },
            input,
        )
    }

    fn descend_postfix(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        context: PostfixContext,
        input: Input<'tokens, 'source>,
    ) -> StepResult<'tokens, 'source> {
        let Some(first) = input.first_token() else {
            return self.primary(syntax_trees, input, context.expression);
        };
        self.frames.push(Frame::Suffixes {
            context,
            source_start: input.source_span(first),
        });
        self.primary(syntax_trees, input, context.expression)
    }

    fn resume(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        frame: Frame,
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
            Frame::Arguments(context) => {
                self.pending_values.push(value);
                let mut input = input;
                if input.at_punctuation(PunctuationKind::Comma) {
                    input = input.take_punctuation(PunctuationKind::Comma, ",")?;
                    if !input.at_punctuation(PunctuationKind::RightParen) {
                        self.frames.push(Frame::Arguments(context));
                        return Ok(Step::Descend(Descent::Expression(context), input));
                    }
                }
                let call = self.pending_calls.pop().expect("pending call");
                self.finish_arguments(syntax_trees, call, input)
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
                if input.at_contextual("satisfies") {
                    let start_span = syntax_trees.expressions.source_span(value);
                    let after_satisfies = input.take_contextual("satisfies")?;
                    let ((trait_name, trait_lifetime_arguments, trait_arguments), rest) =
                        crate::contracts::conformance::parse_conformance_trait_application(
                            syntax_trees,
                            after_satisfies,
                        )?;
                    if !rest.at_punctuation(PunctuationKind::ColonColon) {
                        return Err(rest.error_here(format!(
                            "requirement binding requires `::requirement` after `{}`",
                            trait_name.as_str(syntax_trees),
                        )));
                    }
                    let rest = rest.take_punctuation(PunctuationKind::ColonColon, "::")?;
                    let (requirement, rest) = rest.take_identifier()?;
                    let input = rest.take_punctuation(PunctuationKind::RightParen, ")")?;
                    let binding =
                        syntax_trees
                            .expressions
                            .insert(ExpressionNode::RequirementBinding(Box::new(
                                syntax_trees::expression::TableRequirementBinding {
                                    machine: value,
                                    trait_name,
                                    trait_lifetime_arguments,
                                    trait_arguments,
                                    requirement,
                                },
                            )));
                    syntax_trees
                        .expressions
                        .set_source_span(binding, start_span);
                    return Ok(Step::Value(binding, input));
                }
                let input = input.take_punctuation(PunctuationKind::RightParen, ")")?;
                Ok(Step::Value(value, input))
            }
            Frame::ArrayLiteral {
                byte_start,
                value_base,
            } => {
                self.pending_values.push(value);
                if let Some(next) = input.take_comma()? {
                    self.frames.push(Frame::ArrayLiteral {
                        byte_start,
                        value_base,
                    });
                    return Ok(Step::Descend(
                        Descent::Expression(ExpressionContext::Default),
                        next,
                    ));
                }
                self.finish_array_literal(syntax_trees, byte_start, value_base, input)
            }
            Frame::StructLiteral(frame) => {
                debug_assert!(self.pending_fields.len() > frame.field_base);
                let field = self
                    .pending_fields
                    .last_mut()
                    .expect("pending struct field");
                debug_assert!(!field.value.is_valid());
                field.value = value;
                let input = input.take_comma()?.unwrap_or(input);
                self.struct_literal_fields(syntax_trees, frame, input)
            }
            Frame::Match(state) => self.match_value(syntax_trees, state, value, input),
            Frame::DestructureField(member) => {
                self.push_destructure_field(syntax_trees, member, MatchFieldAction::Equal(value))?;
                self.destructure_fields(syntax_trees, input, true)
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
        let next_operator = if let Some((right_shift_span, rest)) = right_shift {
            let (policy, rest) = take_right_shift_policy(right_shift_span, rest)?;
            Some((
                BinaryOperator::ShiftRight,
                SHIFT_PRECEDENCE,
                right_shift_span,
                policy,
                rest,
            ))
        } else if let Some(punctuation) = input.first_punctuation() {
            let operator_metadata = match kind {
                ChainKind::Logical => lookup_logical_operator(punctuation)
                    .map(|(operator, precedence)| (operator, precedence, ArithmeticDomain::Exact)),
                ChainKind::Arithmetic | ChainKind::StaticArgument => {
                    lookup_arithmetic_operator(punctuation)
                }
            };
            match operator_metadata {
                Some((operator, precedence, policy)) => Some((
                    operator,
                    precedence,
                    input.current_source_span(),
                    policy,
                    input.take_punctuation(punctuation, punctuation_label(punctuation))?,
                )),
                None => None,
            }
        } else {
            None
        };
        let Some((operator, precedence, operator_span, policy, after_operator)) = next_operator
        else {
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
            && precedence >= EQUALITY_PRECEDENCE
            && let Some(pending) = self.operators[base..].last()
            && pending.precedence >= EQUALITY_PRECEDENCE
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
        while let Some(token) = input.first_token() {
            match token.kind {
                tokens::TokenKind::Punctuation(PunctuationKind::ColonColon)
                    if input.at_expression_arguments() =>
                {
                    let (machine_arguments, rest) = try_parse_static_machine_arguments(
                        syntax_trees,
                        input,
                    )?
                    .ok_or_else(|| {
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
                tokens::TokenKind::Punctuation(PunctuationKind::LeftParen) => {
                    let after_open = input.take_punctuation(PunctuationKind::LeftParen, "(")?;
                    return self.begin_arguments(
                        syntax_trees,
                        context.expression,
                        ArgumentsPurpose::Call {
                            callee: expression,
                            machine_arguments: StaticCallArguments::default(),
                            context,
                        },
                        after_open,
                        source_start,
                    );
                }
                tokens::TokenKind::Punctuation(PunctuationKind::LeftBracket) => {
                    let operator_span = input.source_span(token);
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
                tokens::TokenKind::Punctuation(PunctuationKind::Dot) => {
                    (expression, input) = parse_member_suffix(syntax_trees, expression, input)?;
                    continue;
                }
                // Accesses form the operand before its prefixes. A cast then
                // applies to that completed operand, including a formed borrow.
                tokens::TokenKind::Keyword(KeywordKind::As)
                    if context.stage == SuffixStage::AfterPrefixes =>
                {
                    (expression, input) = parse_cast_suffix(syntax_trees, expression, input)?;
                    continue;
                }
                tokens::TokenKind::Identifier
                | tokens::TokenKind::NumericLiteral(_)
                | tokens::TokenKind::StringLiteral
                | tokens::TokenKind::Keyword(_)
                | tokens::TokenKind::Punctuation(_)
                | tokens::TokenKind::Whitespace
                | tokens::TokenKind::Comment(_) => break,
            }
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
        let separator_input = input;
        let input = take_range_separator(input, end_inclusive)?;
        if input.at_punctuation(PunctuationKind::RightBracket) {
            if end_inclusive {
                return Err(separator_input.error_here_with_kind(
                    diagnostics::ParseRefusalKind::InclusiveRangeMissingEnd,
                    "inclusive range `..=` requires an end expression",
                ));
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

    /// Publish the completed list only after its closing delimiter was accepted.
    fn finish_values(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        value_base: usize,
    ) -> HandleSpan<ExpressionHandle> {
        if value_base == self.pending_values.len() {
            return HandleSpan::empty();
        }
        syntax_trees
            .expressions
            .insert_expression_handles(self.pending_values.drain(value_base..))
    }

    fn finish_array_literal(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        byte_start: usize,
        value_base: usize,
        input: Input<'tokens, 'source>,
    ) -> StepResult<'tokens, 'source> {
        let rest = input.take_punctuation(PunctuationKind::RightBracket, "]")?;
        let closing = input.current_source_span();
        let source = SourceSpan::new(closing.source_id, Span::new(byte_start, closing.span.end));
        let values = self.finish_values(syntax_trees, value_base);
        let expression = spanned(syntax_trees, ExpressionNode::ArrayLiteral(values), source);
        Ok(Step::Value(expression, rest))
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
            value_base: self.pending_values.len(),
            purpose,
        };
        if !input.at_punctuation(PunctuationKind::RightParen)
            && !input.at_punctuation(PunctuationKind::Semicolon)
        {
            let context = context.value();
            self.pending_calls.push(frame);
            self.frames.push(Frame::Arguments(context));
            return Ok(Step::Descend(Descent::Expression(context), input));
        }
        self.finish_arguments(syntax_trees, frame, input)
    }

    fn finish_arguments(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        frame: ArgumentsFrame,
        input: Input<'tokens, 'source>,
    ) -> StepResult<'tokens, 'source> {
        let ((evidence_arguments, closing), input) = finish_argument_lanes(syntax_trees, input)?;
        let arguments = self.finish_values(syntax_trees, frame.value_base);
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
                if let Some(qualifiers) = input.file_qualifiers() {
                    qualifiers.mark_build_call(syntax_trees, expression);
                }
                self.suffixes(syntax_trees, context, expression, input, frame.source_start)
            }
            ArgumentsPurpose::AppliedRequirement {
                receiver,
                target,
                machine_arguments,
            } => {
                let call = syntax_trees
                    .expressions
                    .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                        callee: ExpressionHandle::invalid(),
                        receiver,
                        target,
                        target_is_static: true,
                        lifetime_arguments: machine_arguments.lifetimes,
                        machine_arguments: machine_arguments.arguments,
                        arguments,
                        evidence_arguments,
                        operational_acknowledgement: Default::default(),
                    })));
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
                | Frame::ArrayLiteral { .. }
                | Frame::StructLiteral(_)
                | Frame::Match(_)
                | Frame::DestructureField(_) => return false,
                Frame::RestoreDepth { .. }
                | Frame::Chain { .. }
                | Frame::Membership { .. }
                | Frame::Unary { .. }
                | Frame::Suffixes { .. }
                | Frame::Group => {}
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
        let Some(first) = input.first_token() else {
            return Err(input.error_here("expected expression"));
        };
        match first.kind {
            tokens::TokenKind::Identifier => {
                match input.spelling(first) {
                    "zero_value" => {
                        let after_name = input.take_contextual("zero_value")?;
                        if after_name.at_expression_arguments() {
                            let after_separator =
                                after_name.take_punctuation(PunctuationKind::ColonColon, "::")?;
                            let after_less =
                                after_separator.take_punctuation(PunctuationKind::Less, "<")?;
                            let (type_reference, rest) =
                                parse_type_reference_handle(syntax_trees, after_less)?;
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
                    "utf16" if input.at_contextual_then_string("utf16") => {
                        let literal_start = input;
                        let input = input.take_contextual("utf16")?;
                        let (literal_text, input) = input.take_string()?;
                        let mut elements = HandleSpan::empty();
                        for unit in literal_text.encode_utf16() {
                            let value = IntegerLiteral::from_value(i64::from(unit));
                            let element = syntax_trees
                                .expressions
                                .insert(ExpressionNode::Integer(value));
                            elements.push_contiguous(
                                syntax_trees.expressions.append_expression_handle(element),
                            );
                        }
                        let expression = spanned(
                            syntax_trees,
                            ExpressionNode::ArrayLiteral(elements),
                            literal_start.source_span_until(input),
                        );
                        return Ok(Step::Value(expression, input));
                    }
                    "spawn"
                        if context.allows_struct_literal()
                            && input
                                .restarted_after_first()
                                .at_punctuation(PunctuationKind::LeftBrace) =>
                    {
                        return Err(input.error_here(
                            "`spawn { ... }` has been removed; start a named machine via a task runtime (`runtime.start::<Worker::run>(...)`) and keep the returned `Task<T>`",
                        ));
                    }
                    _ => {}
                }
                self.primary_identifier_head(syntax_trees, input, input.source_span(first), context)
            }
            tokens::TokenKind::NumericLiteral(tokens::NumericLiteralKind::Integer(_)) => {
                let source_span = input.source_span(first);
                let (literal, input) = input.take_integer_literal()?;
                let expression =
                    spanned(syntax_trees, ExpressionNode::Integer(literal), source_span);
                Ok(Step::Value(expression, input))
            }
            tokens::TokenKind::NumericLiteral(tokens::NumericLiteralKind::Float(_)) => {
                let source_span = input.source_span(first);
                let (value, input) = input.take_float_text()?;
                let expression = spanned(syntax_trees, ExpressionNode::Float(value), source_span);
                Ok(Step::Value(expression, input))
            }
            tokens::TokenKind::StringLiteral => {
                let source_span = input.source_span(first);
                let (value, input) = input.take_string_bytes()?;
                let expression = spanned(syntax_trees, ExpressionNode::String(value), source_span);
                Ok(Step::Value(expression, input))
            }
            tokens::TokenKind::Keyword(keyword) => match keyword {
                KeywordKind::True => {
                    let source_span = input.source_span(first);
                    let input = input.take_keyword(KeywordKind::True, "true")?;
                    let expression =
                        spanned(syntax_trees, ExpressionNode::Boolean(true), source_span);
                    Ok(Step::Value(expression, input))
                }
                KeywordKind::False => {
                    let source_span = input.source_span(first);
                    let input = input.take_keyword(KeywordKind::False, "false")?;
                    let expression =
                        spanned(syntax_trees, ExpressionNode::Boolean(false), source_span);
                    Ok(Step::Value(expression, input))
                }
                KeywordKind::SelfValue => {
                    if context.allows_logical_subject() {
                        let source_span = input.source_span(first);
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
                    Err(input.error_here(
                        "implicit `self` is retired; name the explicit parameter or domain subject",
                    ))
                }
                KeywordKind::Match => {
                    let match_start_token = input.token_position();
                    let input = input.take_keyword(KeywordKind::Match, "match")?;
                    let subjectless = input.at_punctuation(PunctuationKind::LeftBrace);
                    let tuple = input.leading_paren_group_has_top_level_comma();
                    let state = MatchFrame {
                        match_start_token,
                        subject_base: self.pending_subjects.len(),
                        tuple,
                        pattern_base: self.pending_patterns.len(),
                        binding_base: self.pending_bindings.len(),
                        arm_base: self.pending_arms.len(),
                        arm_start_token: match_start_token,
                        phase: MatchPhase::Subject,
                    };
                    // `match { a > b -> a, _ -> b }`: no subject; each arm tests a
                    // condition over existing values (patterns.md, "Bare names in
                    // dispatch arms").
                    if subjectless {
                        let input = input.take_punctuation(PunctuationKind::LeftBrace, "{")?;
                        return self.match_arms(syntax_trees, state, input);
                    }
                    let input = if tuple {
                        input.take_punctuation(PunctuationKind::LeftParen, "(")?
                    } else {
                        input
                    };
                    self.frames.push(Frame::Match(state));
                    Ok(Step::Descend(
                        Descent::Expression(ExpressionContext::NoStructLiteral),
                        input,
                    ))
                }
                _ if input.at_name_like() => self.primary_path_head(syntax_trees, input, context),
                KeywordKind::As
                | KeywordKind::CallingConvention
                | KeywordKind::Capability
                | KeywordKind::Contains
                | KeywordKind::Data
                | KeywordKind::Else
                | KeywordKind::Foreign
                | KeywordKind::Host
                | KeywordKind::If
                | KeywordKind::Let
                | KeywordKind::Library
                | KeywordKind::Loop
                | KeywordKind::Machine
                | KeywordKind::Owns
                | KeywordKind::Platform
                | KeywordKind::Public
                | KeywordKind::Return
                | KeywordKind::State
                | KeywordKind::Struct
                | KeywordKind::Target
                | KeywordKind::Transition
                | KeywordKind::Use
                | KeywordKind::When
                | KeywordKind::While => Err(input.error_here("expected expression")),
            },
            tokens::TokenKind::Punctuation(punctuation) => match punctuation {
                PunctuationKind::At
                    if context.allows_type_expression()
                        && starts_lifetime_reference_type(input) =>
                {
                    let reference_start = input;
                    let (reference, after_reference) =
                        parse_type_reference_handle(syntax_trees, input)?;
                    let expression = spanned(
                        syntax_trees,
                        ExpressionNode::TypeExpression(reference),
                        reference_start.source_span_until(after_reference),
                    );
                    Ok(Step::Value(expression, after_reference))
                }
                PunctuationKind::LeftParen => {
                    let input = input.take_punctuation(PunctuationKind::LeftParen, "(")?;
                    self.frames.push(Frame::Group);
                    Ok(Step::Descend(Descent::Expression(context.grouped()), input))
                }
                PunctuationKind::LeftBracket => {
                    if context.allows_type_expression() && starts_fixed_array_type(input) {
                        let array_type_start = input;
                        let (type_reference, input) =
                            parse_type_reference_handle(syntax_trees, input)?;
                        let expression = syntax_trees
                            .expressions
                            .insert(ExpressionNode::TypeExpression(type_reference));
                        syntax_trees
                            .expressions
                            .set_source_span(expression, array_type_start.source_span_until(input));
                        return Ok(Step::Value(expression, input));
                    }
                    let byte_start = first.span.start;
                    let value_base = self.pending_values.len();
                    let input = input.after_raw_prefix(1);
                    if input.at_punctuation(PunctuationKind::RightBracket) {
                        return self.finish_array_literal(
                            syntax_trees,
                            byte_start,
                            value_base,
                            input,
                        );
                    }
                    self.frames.push(Frame::ArrayLiteral {
                        byte_start,
                        value_base,
                    });
                    Ok(Step::Descend(
                        Descent::Expression(ExpressionContext::Default),
                        input,
                    ))
                }
                PunctuationKind::Pipe => self.primary_path_head(syntax_trees, input, context),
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
                | PunctuationKind::Apostrophe
                | PunctuationKind::Caret
                | PunctuationKind::Comma
                | PunctuationKind::Hash
                | PunctuationKind::LeftBrace
                | PunctuationKind::RightBrace
                | PunctuationKind::RightBracket
                | PunctuationKind::RightParen
                | PunctuationKind::Semicolon
                | PunctuationKind::Question
                | PunctuationKind::Tilde => Err(input.error_here("expected expression")),
            },
            tokens::TokenKind::Whitespace | tokens::TokenKind::Comment(_) => {
                Err(input.error_here("expected expression"))
            }
        }
    }

    /// Fast path for an identifier-headed primary operand: when the identifier is
    /// not followed by `::`, skip the multi-segment path and static-application
    /// probes completely and emit bare names and single-segment struct literals
    /// without leaking an identifier-path arena entry or allocating a joined string.
    fn primary_identifier_head(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        input: Input<'tokens, 'source>,
        source_span: SourceSpan,
        context: ExpressionContext,
    ) -> StepResult<'tokens, 'source> {
        let after_first = input.restarted_after_first();
        if after_first.at_path_member() || after_first.at_expression_arguments() {
            return self.primary_path_head(syntax_trees, input, context);
        }
        let start = input;
        let (name, rest) = input.take_identifier()?;
        if context.allows_type_expression()
            && (rest.at_punctuation(PunctuationKind::Less) || rest.at_contextual("in"))
            && let Some((type_reference, after_type)) = try_generic_type_operand(
                syntax_trees,
                start,
                !context.allows_struct_literal(),
                |after_type| self.is_equality_operand(after_type),
            )
        {
            let expression = syntax_trees
                .expressions
                .insert(ExpressionNode::TypeExpression(type_reference));
            syntax_trees
                .expressions
                .set_source_span(expression, start.source_span_until(after_type));
            return Ok(Step::Value(expression, after_type));
        }
        if context.allows_struct_literal() && rest.at_punctuation(PunctuationKind::LeftBrace) {
            return self.begin_struct_literal(
                syntax_trees,
                context,
                rest,
                name,
                TypeReferenceHandle::invalid(),
            );
        }
        let member = syntax_trees.expressions.append_identifier_path_member(name);
        let expression = syntax_trees.expressions.insert(ExpressionNode::Name {
            members: HandleSpan::from_parts(member, 1),
            application: None,
        });
        syntax_trees
            .expressions
            .set_source_span(expression, source_span);
        Ok(Step::Value(expression, rest))
    }

    fn primary_path_head(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        input: Input<'tokens, 'source>,
        context: ExpressionContext,
    ) -> StepResult<'tokens, 'source> {
        let start = input;
        let after_application = start.after_uninvoked_application();
        let requirement = after_application.and_then(applied_requirement_member);
        if after_application.is_some()
            && !matches!(requirement, Some(RequirementHead::Called { .. }))
            && let Some((path, rest)) = try_uninvoked_application(syntax_trees, start, None)
        {
            if context.allows_struct_literal() && rest.at_punctuation(PunctuationKind::LeftBrace) {
                let constructor = path
                    .selected_name(syntax_trees)
                    .expect("a parsed constructor has a path");
                let application = syntax_trees
                    .type_references
                    .insert(TypeReferenceNode::ConstructorCarrier(Box::new(path)));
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
        if let Some(RequirementHead::Called { separator }) = requirement
            && let Some((head, rest)) = try_applied_requirement_head(syntax_trees, start, separator)
        {
            let rest = rest.take_punctuation(PunctuationKind::LeftParen, "(")?;
            return self.begin_arguments(
                syntax_trees,
                ExpressionContext::Default,
                ArgumentsPurpose::AppliedRequirement {
                    receiver: head.receiver,
                    target: head.target,
                    machine_arguments: head.machine_arguments,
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
            && (input.at_punctuation(PunctuationKind::Less) || input.at_contextual("in"))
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
            let constructor = Identifier::from_path(syntax_trees, members);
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
        Ok(Step::Value(expression, input))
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
        let frame = StructLiteralFrame {
            constructor_name,
            application_type,
            context: context.value(),
            field_base: self.pending_fields.len(),
        };
        self.struct_literal_fields(syntax, frame, input)
    }

    /// The next `name: value` field of a struct literal, or its closing `}`.
    fn struct_literal_fields(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        frame: StructLiteralFrame,
        mut input: Input<'tokens, 'source>,
    ) -> StepResult<'tokens, 'source> {
        let zero_omitted_fields = input.at_punctuation(PunctuationKind::DotDot);
        if zero_omitted_fields {
            input = input.after_raw_prefix(1);
            input = input.take_comma()?.unwrap_or(input);
            if !input.at_punctuation(PunctuationKind::RightBrace) {
                return Err(
                    input.error_here("field omission marker must be final and has no operand")
                );
            }
        } else if !input.at_punctuation(PunctuationKind::RightBrace) {
            let (qualifier, name, rest) = if input.at_punctuation(PunctuationKind::Pipe) {
                if let Ok((head, after_head)) = input.take_path_head()
                    && after_head.at_punctuation(PunctuationKind::ColonColon)
                {
                    let after_colons =
                        after_head.take_punctuation(PunctuationKind::ColonColon, "::")?;
                    let (name, rest) = after_colons.take_identifier()?;
                    (Some(head), name, rest)
                } else {
                    let (name, rest) = input.take_identifier()?;
                    (None, name, rest)
                }
            } else {
                let (head, after_head) = input.take_identifier()?;
                if after_head.at_punctuation(PunctuationKind::ColonColon) {
                    let after_colons =
                        after_head.take_punctuation(PunctuationKind::ColonColon, "::")?;
                    let (name, rest) = after_colons.take_identifier()?;
                    (Some(head), name, rest)
                } else {
                    (None, head, after_head)
                }
            };
            let input = rest.take_punctuation(PunctuationKind::Colon, ":")?;
            self.pending_fields.push(TableStructLiteralField {
                qualifier,
                name,
                value: ExpressionHandle::invalid(),
            });
            let context = frame.context;
            self.frames.push(Frame::StructLiteral(frame));
            return Ok(Step::Descend(Descent::Expression(context), input));
        }

        let closing = input.current_source_span();
        let mut source = frame.constructor_name.source_span();
        debug_assert_eq!(source.source_id, closing.source_id);
        source.span.end = closing.span.end;
        let fields = if self.pending_fields.len() == frame.field_base {
            HandleSpan::empty()
        } else {
            syntax_trees
                .expressions
                .insert_struct_fields(self.pending_fields.drain(frame.field_base..))
        };
        let literal = TableStructLiteral {
            zero_omitted_fields,
            application_type: frame.application_type,
            constructor_name: frame.constructor_name,
            fields,
        };
        let expression = spanned(syntax_trees, ExpressionNode::StructLiteral(literal), source);
        Ok(Step::Value(expression, input.after_raw_prefix(1)))
    }

    fn match_value(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        state: MatchFrame,
        value: ExpressionHandle,
        input: Input<'tokens, 'source>,
    ) -> StepResult<'tokens, 'source> {
        match state.phase {
            MatchPhase::Subject => {
                self.pending_subjects
                    .push(syntax_trees.expressions.insert_match_subject(value));
                let mut input = input;
                if state.tuple {
                    if input.at_punctuation(PunctuationKind::Comma) {
                        input = input.take_punctuation(PunctuationKind::Comma, ",")?;
                        if !input.at_punctuation(PunctuationKind::RightParen) {
                            self.frames.push(Frame::Match(state));
                            return Ok(Step::Descend(
                                Descent::Expression(ExpressionContext::NoStructLiteral),
                                input,
                            ));
                        }
                    }
                    input = input.take_punctuation(PunctuationKind::RightParen, ")")?;
                }
                let input = input.take_punctuation(PunctuationKind::LeftBrace, "{")?;
                self.match_arms(syntax_trees, state, input)
            }
            MatchPhase::Condition => self.match_after_pattern(syntax_trees, state, value, input),
            MatchPhase::Value(guard) => self.match_arm(syntax_trees, state, guard, value, input),
        }
    }

    fn match_arms(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        mut state: MatchFrame,
        input: Input<'tokens, 'source>,
    ) -> StepResult<'tokens, 'source> {
        if !input.at_punctuation(PunctuationKind::RightBrace) {
            state.arm_start_token = input.token_position();
            let subjects = &self.pending_subjects[state.subject_base..];
            if subjects.is_empty() {
                if input.at_contextual("_") {
                    return self.match_after_pattern(
                        syntax_trees,
                        state,
                        ExpressionHandle::invalid(),
                        input.take_contextual("_")?,
                    );
                }
                state.phase = MatchPhase::Condition;
                self.frames.push(Frame::Match(state));
                return Ok(Step::Descend(
                    Descent::Expression(ExpressionContext::NoStructLiteral),
                    input,
                ));
            }
            let (guard, rest) = parse_dispatch_row(
                syntax_trees,
                input,
                subjects.iter().copied(),
                &mut self.pending_patterns,
                &mut self.pending_bindings,
            )?;
            return self.match_after_pattern(syntax_trees, state, guard, rest);
        }
        let input = input.take_punctuation(PunctuationKind::RightBrace, "}")?;
        if self.pending_arms.len() == state.arm_base {
            return Err(input.error_here("match expression must have at least one arm"));
        }
        let subjects = if self.pending_subjects.len() == state.subject_base {
            HandleSpan::empty()
        } else {
            syntax_trees
                .expressions
                .insert_match_captures(self.pending_subjects.drain(state.subject_base..))
        };
        let arms = syntax_trees
            .expressions
            .insert_match_arms(self.pending_arms.drain(state.arm_base..));
        let expression =
            syntax_trees
                .expressions
                .insert(ExpressionNode::Match(TableMatchExpression {
                    subjects,
                    arms,
                }));
        syntax_trees.expressions.set_source_span(
            expression,
            input.source_span_from_token(state.match_start_token),
        );
        Ok(Step::Value(expression, input))
    }

    fn match_after_pattern(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        mut state: MatchFrame,
        guard: ExpressionHandle,
        rest: Input<'tokens, 'source>,
    ) -> StepResult<'tokens, 'source> {
        let rest = rest.take_punctuation(PunctuationKind::Arrow, "->")?;
        if rest.at_punctuation(PunctuationKind::LeftBrace) {
            let (block, rest) = crate::statements::sequence::parse_block_value(syntax_trees, rest)?;
            return self.match_arm(syntax_trees, state, guard, block, rest);
        }
        state.phase = MatchPhase::Value(guard);
        self.frames.push(Frame::Match(state));
        Ok(Step::Descend(
            Descent::Expression(ExpressionContext::Default),
            rest,
        ))
    }

    fn match_arm(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        state: MatchFrame,
        guard: ExpressionHandle,
        value: ExpressionHandle,
        rest: Input<'tokens, 'source>,
    ) -> StepResult<'tokens, 'source> {
        let value = rewrite_row_bindings(
            syntax_trees,
            value,
            &self.pending_bindings[state.binding_base..],
        );
        self.pending_bindings.truncate(state.binding_base);
        let patterns = syntax_trees.expressions.insert_match_patterns(
            self.pending_patterns
                .drain(state.pattern_base..)
                .map(|slot| slot.pattern),
        );
        self.pending_arms.push(TableMatchArm {
            patterns,
            guard,
            value,
            source_span: rest.source_span_from_token(state.arm_start_token),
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
                self.match_has_rest = true;
                input = input.take_punctuation(PunctuationKind::DotDot, "..")?;
                continue;
            }
            let (member, rest) = input.take_identifier()?;
            let (action, rest) = if rest.at_punctuation(PunctuationKind::Colon) {
                let rest = rest.take_punctuation(PunctuationKind::Colon, ":")?;
                self.frames.push(Frame::DestructureField(member));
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
            self.push_destructure_field(syntax_trees, member, action)?;
            input = rest;
        }

        let proof_selectors = if input.at_punctuation(PunctuationKind::Semicolon) {
            input = input.take_punctuation(PunctuationKind::Semicolon, ";")?;
            // Selectors contain no nested expressions. The suffix stays
            // contiguous and only commits once its closing brace is read.
            syntax_trees
                .statements
                .try_insert_outcome_proof_selectors(|selectors| {
                    while !input.at_punctuation(PunctuationKind::RightBrace) {
                        let (selector, rest) =
                            take_outcome_proof_selector(input, selectors.inserted())?;
                        selectors.insert(selector);
                        let Some(next) = rest.take_comma()? else {
                            input = rest;
                            break;
                        };
                        input = next;
                    }
                    input = input.take_punctuation(PunctuationKind::RightBrace, "}")?;
                    Ok(())
                })?
        } else {
            input = input.take_punctuation(PunctuationKind::RightBrace, "}")?;
            HandleSpan::empty()
        };
        let fields = if self.pending_match_fields.is_empty() {
            HandleSpan::empty()
        } else {
            syntax_trees
                .expressions
                .insert_match_fields(self.pending_match_fields.drain(..))
        };
        Ok(Step::Fields(
            DestructureFields {
                fields,
                has_rest: self.match_has_rest,
                proof_selectors,
            },
            input,
        ))
    }

    fn push_destructure_field(
        &mut self,
        syntax_trees: &SyntaxTrees,
        member: Identifier,
        action: MatchFieldAction,
    ) -> Result<(), ParseError> {
        if member.as_str(syntax_trees) == "case" {
            return Err(ParseError::at_source_span(
                "the `case` pattern selector is retired; hold the sum in a record field and match that field instead",
                member.source_span(),
            ));
        }
        self.pending_match_fields.push(TableMatchField {
            member,
            component: language_core::PatternComponent::Fields,
            selector: language_core::PatternSelector::Name,
            action,
        });
        Ok(())
    }
}

fn take_outcome_proof_selector<'tokens, 'source>(
    input: Input<'tokens, 'source>,
    prior: &[TableOutcomeProofSelector],
) -> ParseResult<'tokens, 'source, TableOutcomeProofSelector> {
    let (output_field, rest) = input.take_identifier()?;
    let (binding, rest) = if rest.at_punctuation(PunctuationKind::Colon) {
        let rest = rest.take_punctuation(PunctuationKind::Colon, ":")?;
        rest.take_identifier()?
    } else {
        (output_field.clone(), rest)
    };
    let output_name = output_field.as_str(&input);
    let binding_name = binding.as_str(&input);
    let mut repeated_binding = false;
    for selector in prior {
        // A repeated output takes precedence over a repeated local name.
        if selector.output_field.as_str(&input) == output_name {
            return Err(input.error_here(format!(
                "outcome proof selector `{output_name}` is bound more than once in this arm"
            )));
        }
        repeated_binding = repeated_binding || selector.binding.as_str(&input) == binding_name;
    }
    if binding_name == "_" {
        return Err(input.error_here("omit an outcome proof selector instead of binding it to `_`"));
    }
    if repeated_binding {
        return Err(input.error_here(format!(
            "outcome evidence term `{binding_name}` is bound more than once in this arm"
        )));
    }
    Ok((
        TableOutcomeProofSelector {
            output_field,
            binding,
        },
        rest,
    ))
}
