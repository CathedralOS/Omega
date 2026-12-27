mod fast_inline;
mod match_expr;
mod primary_and_struct;
mod suffixes_and_calls;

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
// error stay identical. `with_machine` borrows the thread-local machine for
// the duration of a top-level call and debug-asserts every scratch stack is
// empty before putting it back.

// Rules that leave the expression grammar — type references, static argument
// lists, and constant-integer probes — re-enter through
// `parse_expression_handle_in`, where each entry runs its own `Machine` loop
// using a spare if the primary machine is active.

use crate::errors::parse_error::ParseError;
use crate::expressions::context::ExpressionContext;
use crate::expressions::membership::extend_membership;
use crate::expressions::operators::{
    INFIX_TABLE, InfixTag, PREC_ARITH_MIN, PREC_EQUALITY, PREC_ORDERING, PREC_SHIFT, UnaryPrefix,
    apply_unary_prefix, insert_binary_expression, may_start_unary_prefix, take_right_shift,
    take_unary_prefix,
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
use crate::token_input::cursor::{FieldSite, Input, ParseResult, parse_path_handle_span};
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
use tokens::{CompactTokenKind, KeywordKind, PunctuationKind};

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

#[inline]
pub(crate) fn parse_expression_handle_in<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    context: ExpressionContext,
) -> ParseResult<'tokens, 'source, ExpressionHandle> {
    let outer_call_depth = input.call_depth();
    let input = input.deepen_call()?;
    let (expression, rest) = with_machine(|machine| {
        let depth = input.depth();
        let mut cursor = input.deepen()?;
        let boolean_context = context.boolean();
        match machine.parse_expr_inline(
            syntax_trees,
            ExprMode::Full,
            boolean_context,
            0,
            depth,
            &mut cursor,
        ) {
            InlineStep::Value(expr) => {
                debug_assert!(machine.frames.is_empty());
                Ok((expr, cursor))
            }
            InlineStep::Descend(descent) => {
                let (parsed, rest) =
                    run_machine_loop(machine, syntax_trees, Step::Descend(descent, cursor))?;
                match parsed {
                    Parsed::Expression(expr) => Ok((expr, rest)),
                    Parsed::DestructureFields(_) => {
                        unreachable!("an expression goal finishes with an expression")
                    }
                }
            }
            InlineStep::Error => Err(machine.take_error()),
        }
    })?;
    Ok((expression, rest.with_call_depth(outer_call_depth)))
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

thread_local! {
    static EXPRESSIONS: std::cell::RefCell<Machine> = Default::default();
    static NESTED_EXPRESSIONS: std::cell::RefCell<Vec<Machine>> = const { std::cell::RefCell::new(Vec::new()) };
}

pub(crate) fn purge_thread_local_scratch() {
    let _ = EXPRESSIONS.try_with(|cell| {
        if let Ok(mut parser) = cell.try_borrow_mut() {
            *parser = Machine::default();
        }
    });
    let _ = NESTED_EXPRESSIONS.try_with(|cell| {
        if let Ok(mut spares) = cell.try_borrow_mut() {
            *spares = Vec::new();
        }
    });
}

#[inline]
fn with_machine<'tokens, 'source, Output>(
    parse: impl FnOnce(&mut Machine) -> ParseResult<'tokens, 'source, Output>,
) -> ParseResult<'tokens, 'source, Output> {
    crate::with_parser(&EXPRESSIONS, &NESTED_EXPRESSIONS, |machine| {
        let result = parse(machine);
        if result.is_err() {
            machine.clear_scratch();
        }
        debug_assert!(
            machine.frames.is_empty()
                && machine.inline_parent == InlineParent::None
                && machine.inline_depth == 0
        );
        debug_assert!(machine.operators.is_empty() && machine.prefixes.is_empty());
        debug_assert!(machine.pending_subjects.is_empty() && machine.pending_arms.is_empty());
        debug_assert!(machine.pending_patterns.is_empty() && machine.pending_fields.is_empty());
        debug_assert!(
            machine.pending_match_fields.is_empty() && machine.pending_bindings.is_empty()
        );
        debug_assert!(
            machine.pending_values.is_empty()
                && machine.pending_calls.is_empty()
                && machine.pending_indexes.is_empty()
                && machine.pending_structs.is_empty()
                && machine.pending_matches.is_empty()
                && machine.pending_destructure_members.is_empty()
        );
        result
    })
}

pub(crate) fn run<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    goal: Goal,
) -> ParseResult<'tokens, 'source, Parsed> {
    let outer_call_depth = input.call_depth();
    let input = input.deepen_call()?;
    let (parsed, rest) =
        with_machine(|machine| run_with_machine(machine, syntax_trees, input, goal))?;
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
    with_machine(|machine| {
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

#[inline]
fn run_with_machine<'tokens, 'source>(
    machine: &mut Machine,
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    goal: Goal,
) -> ParseResult<'tokens, 'source, Parsed> {
    let descent = match goal {
        Goal::Expression(context) => Descent::Expression(context),
        Goal::ConstInteger => Descent::ConstInteger,
        Goal::DestructureFields => Descent::DestructureFields,
    };
    run_machine_loop(machine, syntax_trees, Step::Descend(descent, input))
}

fn run_machine_loop<'tokens, 'source>(
    machine: &mut Machine,
    syntax_trees: &mut SyntaxTrees,
    mut step: Step<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, Parsed> {
    loop {
        step = match step {
            Step::Descend(descent, input) => {
                machine.order_suspensions();
                machine.descend(syntax_trees, descent, input)?
            }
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
    /// `parse_expression_handle_in`: one nesting level, then unified Pratt chain.
    Expression(ExpressionContext),
    /// A constant integer: one nesting level, then static-argument arithmetic chain.
    ConstInteger,
    DestructureFields,
}

/// Guards O(1)-stack inline parsing of one level of flat `(expr)`, `arr[expr]`,
/// `f(a, b)`, or `S { a: 1, b: 2 }` without touching `frames` / `run_machine_loop`.
/// Also carries exact enclosing context for `is_equality_operand`.
#[derive(Clone, Copy, PartialEq, Eq, Default)]
enum InlineParent {
    #[default]
    None,
    Group {
        outer_op_base: usize,
    },
    Isolated,
}

/// Compact 12-byte return value for hot expression methods taking `&mut Input`,
/// avoiding 80-byte `Result<Step<Input>, ParseError>` stack return traffic on ARM64.
enum InlineStep {
    Value(ExpressionHandle),
    Descend(Descent),
    Error,
}

enum Step<'tokens, 'source> {
    Descend(Descent, Input<'tokens, 'source>),
    Value(ExpressionHandle, Input<'tokens, 'source>),
    Fields(DestructureFields, Input<'tokens, 'source>),
}

type StepResult<'tokens, 'source> = Result<Step<'tokens, 'source>, ParseError>;

#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
enum ExprMode {
    /// Full expression: logical, comparison, membership, bitwise, shift, arithmetic.
    Full,
    /// Constant integer inside static `<...>`: bitwise, `<<`, additive, multiplicative only.
    ConstInteger,
}

/// An operator whose right operand is still being parsed, kept on the
/// machine's shared operator stack above its expression's base.
struct PendingOperator {
    left: ExpressionHandle,
    operator: BinaryOperator,
    precedence: u8, // Higher binds tighter (unified 0..=10 Pratt ladder).
    // The input stream already guarantees u32 byte offsets. All operators
    // in a reduction belong to the same source, including split shifts.
    byte_start: u32,
    byte_length: u8,
    policy: ArithmeticDomain,
}

#[derive(Clone, Copy)]
enum Frame {
    /// Unified expression continuation: combines depth/constant restoration,
    /// logical/comparison/arithmetic precedence chain, and membership state
    /// into one 16-byte frame so suspending never splices multiple frames.
    Expr {
        mode: ExprMode,
        context: ExpressionContext,
        flags: u8, // bit 0: restore_constant, bit 1: saved_constant_position, bit 2: only_logical
        depth: u16,
        base: u32,
    },
    /// Unary prefixes, on the shared prefix stack from `base` upward, applied
    /// to the finished postfix operand innermost first.
    Unary {
        base: u32,
        context: ExpressionContext,
        source_start_token: u32,
    },
    /// Postfix calls, indexes, members and casts after a primary operand.
    Suffixes {
        context: PostfixContext,
        source_start_token: u32,
    },
    Arguments(ExpressionContext),
    IndexStart,
    IndexEnd {
        start: ExpressionHandle,
        end_inclusive: bool,
    },
    Group,
    ArrayLiteral {
        byte_start: u32,
        value_base: u32,
    },
    StructLiteral,
    Match,
    DestructureField,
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
struct Suspensions {
    frames: u32,
    indexes: u32,
    structs: u32,
    calls: u32,
}

#[derive(Default)]
pub(crate) struct Machine {
    suspended: Suspensions,
    frames: Vec<Frame>,
    operators: Vec<PendingOperator>,
    prefixes: Vec<UnaryPrefix>,
    // Calls and arrays share a stack of handles. Closing a list publishes
    // only its suffix. Keep large call records off the common frame stack.
    pending_values: Vec<ExpressionHandle>,
    pending_calls: Vec<ArgumentsFrame>,
    pending_indexes: Vec<IndexSite>,
    pending_structs: Vec<StructLiteralFrame>,
    pending_matches: Vec<MatchFrame>,
    pending_destructure_members: Vec<Identifier>,
    inline_op_base: usize,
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
    error: Option<ParseError>,
    inline_parent: InlineParent,
    inline_depth: u8,
}

const MAX_INLINE_DEPTH: u8 = 16;
const FLAG_RESTORE_CONSTANT: u8 = 1 << 0;
const FLAG_SAVED_CONSTANT: u8 = 1 << 1;
const FLAG_ONLY_LOGICAL: u8 = 1 << 2;

impl Machine {
    pub(crate) fn clear_scratch(&mut self) {
        self.suspended = Suspensions::default();
        self.frames.clear();
        self.operators.clear();
        self.prefixes.clear();
        self.pending_values.clear();
        self.pending_calls.clear();
        self.pending_indexes.clear();
        self.pending_structs.clear();
        self.pending_matches.clear();
        self.pending_destructure_members.clear();
        self.inline_op_base = 0;
        self.pending_fields.clear();
        self.pending_match_fields.clear();
        self.match_has_rest = false;
        self.pending_subjects.clear();
        self.pending_patterns.clear();
        self.pending_bindings.clear();
        self.pending_arms.clear();
        self.error = None;
        self.inline_parent = InlineParent::None;
        self.inline_depth = 0;
    }

    #[cold]
    #[inline(never)]
    fn fail(&mut self, error: ParseError) -> InlineStep {
        self.error = Some(error);
        InlineStep::Error
    }

    #[cold]
    #[inline(never)]
    fn take_error(&mut self) -> ParseError {
        self.error
            .take()
            .expect("failed inline step must record error")
    }

    // Inline rules suspend innermost first. Append during unwind and put
    // just this batch in pop order once, before the next descent. No outer
    // continuation or payload moves while a child expression is active.
    #[inline]
    fn suspend(&mut self, frame: Frame) {
        self.frames.push(frame);
        self.suspended.frames += 1;
    }

    fn order_suspensions(&mut self) {
        fn order<Row>(rows: &mut [Row], count: u32) {
            if count > 1 {
                let first = rows.len() - count as usize;
                rows[first..].reverse();
            }
        }
        let batch = std::mem::take(&mut self.suspended);
        order(&mut self.frames, batch.frames);
        order(&mut self.pending_indexes, batch.indexes);
        order(&mut self.pending_structs, batch.structs);
        order(&mut self.pending_calls, batch.calls);
    }

    #[inline]
    fn reduce_operators_above(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        base: usize,
        source_id: source_text::SourceId,
        min_precedence: u8,
        mut expression: ExpressionHandle,
    ) -> ExpressionHandle {
        while self.operators.len() > base {
            if self.operators.last().expect("pending operator").precedence < min_precedence {
                break;
            }
            let pending = self.operators.pop().expect("pending operator");
            expression = insert_binary_expression(
                syntax_trees,
                pending.left,
                pending.operator,
                pending.policy,
                expression,
                SourceSpan::new(
                    source_id,
                    Span::new(
                        pending.byte_start as usize,
                        pending.byte_start as usize + usize::from(pending.byte_length),
                    ),
                ),
            );
        }
        expression
    }

    fn descend<'tokens, 'source>(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        descent: Descent,
        input: Input<'tokens, 'source>,
    ) -> StepResult<'tokens, 'source> {
        match descent {
            Descent::Expression(context) => {
                let depth = input.depth();
                let mut cursor = input.deepen()?;
                let context = context.boolean();
                match self.parse_expr_inline(
                    syntax_trees,
                    ExprMode::Full,
                    context,
                    0,
                    depth,
                    &mut cursor,
                ) {
                    InlineStep::Value(expression) => Ok(Step::Value(expression, cursor)),
                    InlineStep::Descend(descent) => Ok(Step::Descend(descent, cursor)),
                    InlineStep::Error => Err(self.take_error()),
                }
            }
            Descent::ConstInteger => {
                let depth = input.depth();
                let saved_constant = input.constant_position();
                let mut cursor = input.with_constant_position(true).deepen()?;
                let flags = FLAG_RESTORE_CONSTANT
                    | if saved_constant {
                        FLAG_SAVED_CONSTANT
                    } else {
                        0
                    };
                match self.parse_expr_inline(
                    syntax_trees,
                    ExprMode::ConstInteger,
                    ExpressionContext::NoStructLiteral,
                    flags,
                    depth,
                    &mut cursor,
                ) {
                    InlineStep::Value(expression) => Ok(Step::Value(expression, cursor)),
                    InlineStep::Descend(descent) => Ok(Step::Descend(descent, cursor)),
                    InlineStep::Error => Err(self.take_error()),
                }
            }
            Descent::DestructureFields => {
                let input = input.take_punctuation(PunctuationKind::LeftBrace, "{")?;
                self.match_has_rest = false;
                self.destructure_fields(syntax_trees, input, false)
            }
        }
    }

    fn descend_postfix<'tokens, 'source>(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        context: PostfixContext,
        input: Input<'tokens, 'source>,
    ) -> StepResult<'tokens, 'source> {
        let Some(first_span) = input.first_source_span() else {
            return self.primary(syntax_trees, input, context.expression);
        };
        let source_start_token = input.token_position();
        match self.primary(syntax_trees, input, context.expression)? {
            Step::Value(expression, rest) => {
                self.suffixes(syntax_trees, context, expression, rest, first_span)
            }
            Step::Descend(descent, next) => {
                self.suspend(Frame::Suffixes {
                    context,
                    source_start_token,
                });
                Ok(Step::Descend(descent, next))
            }
            Step::Fields(..) => unreachable!("primary never returns fields"),
        }
    }

    fn resume<'tokens, 'source>(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        frame: Frame,
        value: ExpressionHandle,
        input: Input<'tokens, 'source>,
    ) -> StepResult<'tokens, 'source> {
        match frame {
            Frame::Expr {
                mode,
                context,
                flags,
                depth,
                base,
            } => {
                let mut cursor = input;
                match self.continue_expr_inline(
                    syntax_trees,
                    fast_inline::InlineExprFrame {
                        mode,
                        context,
                        flags,
                        depth,
                        base: base as usize,
                    },
                    value,
                    &mut cursor,
                ) {
                    InlineStep::Value(expression) => Ok(Step::Value(expression, cursor)),
                    InlineStep::Descend(descent) => Ok(Step::Descend(descent, cursor)),
                    InlineStep::Error => Err(self.take_error()),
                }
            }
            Frame::Unary {
                base,
                context,
                source_start_token,
            } => {
                let mut expression = value;
                while self.prefixes.len() > base as usize {
                    let prefix = self.prefixes.pop().expect("prefix above its base");
                    expression = apply_unary_prefix(syntax_trees, expression, prefix)?;
                }
                let source_start = input.token_source_span(source_start_token);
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
                source_start_token,
            } => {
                let source_start = input.token_source_span(source_start_token);
                self.suffixes(syntax_trees, context, value, input, source_start)
            }
            Frame::Arguments(context) => {
                self.pending_values.push(value);
                let mut input = input;
                if input.at_punctuation(PunctuationKind::Comma) {
                    input = input.take_punctuation(PunctuationKind::Comma, ",")?;
                    if !input.at_punctuation(PunctuationKind::RightParen) {
                        self.suspend(Frame::Arguments(context));
                        return Ok(Step::Descend(Descent::Expression(context), input));
                    }
                }
                let call = self.pending_calls.pop().expect("pending call");
                self.finish_arguments(syntax_trees, call, input)
            }
            Frame::IndexStart => {
                let site = self.pending_indexes.pop().expect("pending index");
                let Some(end_inclusive) = range_separator(&input) else {
                    return self.finish_index(syntax_trees, site, value, input);
                };
                self.range_end(syntax_trees, site, value, end_inclusive, input)
            }
            Frame::IndexEnd {
                start,
                end_inclusive,
            } => {
                let site = self.pending_indexes.pop().expect("pending index");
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
                            .insert(ExpressionNode::RequirementBinding(std::sync::Arc::new(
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
                    self.suspend(Frame::ArrayLiteral {
                        byte_start,
                        value_base,
                    });
                    return Ok(Step::Descend(
                        Descent::Expression(ExpressionContext::Default),
                        next,
                    ));
                }
                self.finish_array_literal(
                    syntax_trees,
                    byte_start as usize,
                    value_base as usize,
                    input,
                )
            }
            Frame::StructLiteral => {
                let frame = self.pending_structs.pop().expect("pending struct");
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
            Frame::Match => {
                let state = self.pending_matches.pop().expect("pending match");
                self.match_value(syntax_trees, state, value, input)
            }
            Frame::DestructureField => {
                let member = self
                    .pending_destructure_members
                    .pop()
                    .expect("pending destructure member");
                self.push_destructure_field(syntax_trees, member, MatchFieldAction::Equal(value))?;
                self.destructure_fields(syntax_trees, input, true)
            }
        }
    }
}
