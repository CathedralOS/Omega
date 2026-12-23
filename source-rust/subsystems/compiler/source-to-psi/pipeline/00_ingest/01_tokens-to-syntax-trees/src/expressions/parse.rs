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
    let (expression, rest) = with_machine(input, |machine| {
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

#[cold]
#[inline(never)]
fn take_nested_machine(file: &crate::FileContext<'_>) -> Box<Machine> {
    file.nested_expressions
        .borrow_mut()
        .pop()
        .unwrap_or_else(|| Box::new(Machine::default()))
}

#[cold]
#[inline(never)]
fn store_nested_machine(file: &crate::FileContext<'_>, machine: Box<Machine>) {
    file.nested_expressions.borrow_mut().push(machine);
}

#[inline]
fn with_machine<'tokens, 'source, Output>(
    input: Input<'tokens, 'source>,
    parse: impl FnOnce(&mut Machine) -> ParseResult<'tokens, 'source, Output>,
) -> ParseResult<'tokens, 'source, Output> {
    let mut machine = match input.file {
        Some(file) => file
            .expression
            .take()
            .unwrap_or_else(|| take_nested_machine(file)),
        None => Box::new(Machine::default()),
    };
    machine.inline_parent = InlineParent::None;
    machine.inline_depth = 0;
    let result = parse(&mut machine)?;
    if let Some(file) = input.file {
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
        if let Some(previous) = file.expression.replace(Some(machine)) {
            store_nested_machine(file, previous);
        }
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
    span: SourceSpan,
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
pub(crate) struct Machine {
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

    #[inline]
    fn insert_frame_at(&mut self, index: usize, frame: Frame) {
        let len = self.frames.len();
        self.frames.push(frame);
        if index < len {
            self.frames[index..=len].rotate_right(1);
        }
    }

    #[inline]
    fn reduce_operators_above(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        base: usize,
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
                pending.span,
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

    /// Unified iterative Pratt expression parser: handles logical, comparison,
    /// membership (`in`), bitwise, shift (`<<`, `>>`), and arithmetic chains in
    /// one tight loop backed by a 256-entry `INFIX_TABLE`, passing `&mut Input`
    /// and returning 12-byte `InlineStep` in registers.
    fn parse_expr_inline<'tokens, 'source>(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        mode: ExprMode,
        context: ExpressionContext,
        flags: u8,
        depth: u16,
        input: &mut Input<'tokens, 'source>,
    ) -> InlineStep {
        let base = self.operators.len();
        let frame_base = self.frames.len();
        let prev_inline_base = self.inline_op_base;
        self.inline_op_base = base;

        match self.parse_operand_inline(syntax_trees, context, input) {
            InlineStep::Value(expr) => {
                let result = self.continue_expr_inline(
                    syntax_trees,
                    mode,
                    context,
                    flags,
                    depth,
                    base,
                    expr,
                    input,
                );
                self.inline_op_base = prev_inline_base;
                result
            }
            InlineStep::Descend(descent) => {
                self.inline_op_base = prev_inline_base;
                self.insert_frame_at(
                    frame_base,
                    Frame::Expr {
                        mode,
                        context,
                        flags,
                        depth,
                        base: base as u32,
                    },
                );
                InlineStep::Descend(descent)
            }
            InlineStep::Error => {
                self.inline_op_base = prev_inline_base;
                InlineStep::Error
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn continue_expr_inline<'tokens, 'source>(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        mode: ExprMode,
        context: ExpressionContext,
        mut flags: u8,
        depth: u16,
        base: usize,
        mut expression: ExpressionHandle,
        input: &mut Input<'tokens, 'source>,
    ) -> InlineStep {
        let prev_inline_base = self.inline_op_base;
        self.inline_op_base = base;

        while let Some(code) = input.first_compact_kind() {
            let entry = INFIX_TABLE[code.0 as usize];
            let (operator, precedence, operator_span, policy, after_operator) = match entry.tag {
                InfixTag::None => break,
                InfixTag::Regular => {
                    let precedence = entry.precedence;
                    if mode == ExprMode::ConstInteger && precedence < PREC_ARITH_MIN {
                        break;
                    }
                    if (flags & FLAG_ONLY_LOGICAL) != 0 && precedence >= PREC_ARITH_MIN {
                        break;
                    }
                    (
                        entry.operator,
                        precedence,
                        input.current_source_span(),
                        entry.policy,
                        input.after_raw_prefix(1),
                    )
                }
                InfixTag::Greater => {
                    if mode == ExprMode::ConstInteger {
                        break;
                    }
                    if (flags & FLAG_ONLY_LOGICAL) == 0
                        && let Some((right_shift_span, policy, after_shift)) =
                            take_right_shift(*input)
                    {
                        (
                            BinaryOperator::ShiftRight,
                            PREC_SHIFT,
                            right_shift_span,
                            policy,
                            after_shift,
                        )
                    } else {
                        (
                            BinaryOperator::Greater,
                            PREC_ORDERING,
                            input.current_source_span(),
                            ArithmeticDomain::Exact,
                            input.after_raw_prefix(1),
                        )
                    }
                }
                InfixTag::Identifier => {
                    if mode != ExprMode::Full
                        || !context.allows_membership()
                        || (flags & FLAG_ONLY_LOGICAL) != 0
                        || input.first_spelling_bytes() != Some(b"in")
                    {
                        break;
                    }
                    expression =
                        self.reduce_operators_above(syntax_trees, base, PREC_ARITH_MIN, expression);
                    match extend_membership(syntax_trees, expression, *input, context) {
                        Ok((membership_expression, after_membership)) => {
                            expression = membership_expression;
                            *input = after_membership;
                        }
                        Err(error) => {
                            self.inline_op_base = prev_inline_base;
                            return self.fail(error);
                        }
                    }
                    flags |= FLAG_ONLY_LOGICAL;
                    continue;
                }
            };

            if precedence == PREC_EQUALITY || precedence == PREC_ORDERING {
                expression =
                    self.reduce_operators_above(syntax_trees, base, PREC_ARITH_MIN, expression);
                if let Some(pending) = self.operators[base..].last()
                    && pending.precedence >= PREC_EQUALITY
                {
                    self.inline_op_base = prev_inline_base;
                    let message = if pending.operator == BinaryOperator::Less
                        && operator == BinaryOperator::Greater
                        && after_operator.at_punctuation(PunctuationKind::LeftParen)
                    {
                        "comparison operators cannot be chained without parentheses; use `name::<T>(...)` for a generic call"
                    } else {
                        "comparison operators cannot be chained without parentheses"
                    };
                    return self.fail(input.error_here(message));
                }
            }

            expression = self.reduce_operators_above(syntax_trees, base, precedence, expression);

            if policy != ArithmeticDomain::Exact && after_operator.constant_position() {
                self.inline_op_base = prev_inline_base;
                return self.fail(ParseError::at_source_span(
                    format!(
                        "the policy operator `{}{}` is not available in a constant expression yet; use it in executable machine code",
                        operator.display_name(),
                        policy.operator_suffix(),
                    ),
                    operator_span,
                ));
            }

            if precedence < PREC_ARITH_MIN {
                flags &= !FLAG_ONLY_LOGICAL;
            }

            self.operators.push(PendingOperator {
                left: expression,
                operator,
                precedence,
                span: operator_span,
                policy,
            });

            *input = after_operator;
            let frame_base = self.frames.len();
            match self.parse_operand_inline(syntax_trees, context, input) {
                InlineStep::Value(next_expression) => {
                    expression = next_expression;
                }
                InlineStep::Descend(descent) => {
                    self.inline_op_base = prev_inline_base;
                    self.insert_frame_at(
                        frame_base,
                        Frame::Expr {
                            mode,
                            context,
                            flags,
                            depth,
                            base: base as u32,
                        },
                    );
                    return InlineStep::Descend(descent);
                }
                InlineStep::Error => {
                    self.inline_op_base = prev_inline_base;
                    return InlineStep::Error;
                }
            }
        }

        self.inline_op_base = prev_inline_base;
        expression = self.reduce_operators_above(syntax_trees, base, 0, expression);
        let mut finished = input.with_depth(depth);
        if (flags & FLAG_RESTORE_CONSTANT) != 0 {
            finished = finished.with_constant_position((flags & FLAG_SAVED_CONSTANT) != 0);
        }
        *input = finished;
        InlineStep::Value(expression)
    }

    /// Hot-path operand parser: inlines the 1-byte unary-prefix pre-filter,
    /// bare identifier / integer / boolean primaries, and `.member` / non-postfix
    /// fast exits without copying 48B `Input` or 80B `Result<Step, ParseError>`.
    #[inline]
    fn parse_operand_inline<'tokens, 'source>(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        context: ExpressionContext,
        input: &mut Input<'tokens, 'source>,
    ) -> InlineStep {
        const COLON_COLON: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::ColonColon);
        const LEFT_PAREN: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftParen);
        const LEFT_BRACKET: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftBracket);
        const LEFT_BRACE: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftBrace);
        const LESS: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Less);
        const DOT: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Dot);
        const AS: u8 = CompactTokenKind::encode_keyword(KeywordKind::As);
        const PIPE: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Pipe);
        const TRUE: u8 = CompactTokenKind::encode_keyword(KeywordKind::True);
        const FALSE: u8 = CompactTokenKind::encode_keyword(KeywordKind::False);

        let code = loop {
            let Some(code) = input.first_compact_kind() else {
                return self.fail(input.error_here("expected expression"));
            };
            if code.0 == CompactTokenKind::IDENTIFIER
                && input.first_spelling_bytes() == Some(b"move")
            {
                let after_move = input.restarted_after_first();
                if after_move.first_compact_kind().map(|kind| kind.0)
                    == Some(CompactTokenKind::IDENTIFIER)
                {
                    *input = after_move;
                    continue;
                }
            }
            if may_start_unary_prefix(code, input) {
                return self.descend_unary_with_prefix(syntax_trees, context, input);
            }
            break code;
        };

        let start_input = *input;
        let mut expression = if code.0 == CompactTokenKind::IDENTIFIER {
            let after_first = start_input.restarted_after_first();
            let next_code = after_first.first_compact_kind().map(|kind| kind.0);
            // `zero_value::<T>()` needs `::`, `spawn { ... }` needs `{`, and `utf16 "..."`
            // needs a string literal; all other identifiers skip source-text inspection.
            if next_code == Some(COLON_COLON)
                || next_code == Some(CompactTokenKind::STRING_LITERAL)
                || (context.allows_struct_literal() && next_code == Some(LEFT_BRACE))
                || (context.allows_type_expression()
                    && (next_code == Some(LESS)
                        || (next_code == Some(CompactTokenKind::IDENTIFIER)
                            && after_first.first_spelling_bytes() == Some(b"in"))))
            {
                return self.descend_postfix_slow(
                    syntax_trees,
                    PostfixContext {
                        expression: context,
                        stage: SuffixStage::AfterPrefixes,
                    },
                    input,
                );
            }
            let source_span = start_input.current_source_span();
            let name = start_input.identifier_at(source_span);
            let member = syntax_trees.expressions.append_identifier_path_member(name);
            let expression = syntax_trees.expressions.insert_spanned(
                ExpressionNode::Name {
                    members: HandleSpan::from_parts(member, 1),
                    application: None,
                },
                source_span,
            );
            match next_code {
                Some(LEFT_PAREN) => {
                    let after_open = after_first.after_raw_prefix(1);
                    return match self.begin_arguments(
                        syntax_trees,
                        context,
                        ArgumentsPurpose::Call {
                            callee: expression,
                            machine_arguments: StaticCallArguments::default(),
                            context: PostfixContext {
                                expression: context,
                                stage: SuffixStage::AfterPrefixes,
                            },
                        },
                        after_open,
                        source_span,
                    ) {
                        Ok(Step::Value(expression, rest)) => {
                            *input = rest;
                            InlineStep::Value(expression)
                        }
                        Ok(Step::Descend(descent, rest)) => {
                            *input = rest;
                            InlineStep::Descend(descent)
                        }
                        Ok(Step::Fields(..)) => {
                            unreachable!("begin_arguments never returns fields")
                        }
                        Err(error) => self.fail(error),
                    };
                }
                Some(DOT | LEFT_BRACKET | AS) => {
                    *input = after_first;
                    expression
                }
                _ => {
                    *input = after_first;
                    return InlineStep::Value(expression);
                }
            }
        } else if code.0 == PIPE
            && let Some((name, after_decl)) = start_input.try_take_simple_file_qualified(
                context.allows_struct_literal(),
                context.allows_type_expression(),
            )
        {
            let source_span = name.source_span();
            let member = syntax_trees.expressions.append_identifier_path_member(name);
            let expression = syntax_trees.expressions.insert_spanned(
                ExpressionNode::Name {
                    members: HandleSpan::from_parts(member, 1),
                    application: None,
                },
                source_span,
            );
            let next_code = after_decl.first_compact_kind().map(|kind| kind.0);
            match next_code {
                Some(LEFT_PAREN) => {
                    let after_open = after_decl.after_raw_prefix(1);
                    return match self.begin_arguments(
                        syntax_trees,
                        context,
                        ArgumentsPurpose::Call {
                            callee: expression,
                            machine_arguments: StaticCallArguments::default(),
                            context: PostfixContext {
                                expression: context,
                                stage: SuffixStage::AfterPrefixes,
                            },
                        },
                        after_open,
                        source_span,
                    ) {
                        Ok(Step::Value(expression, rest)) => {
                            *input = rest;
                            InlineStep::Value(expression)
                        }
                        Ok(Step::Descend(descent, rest)) => {
                            *input = rest;
                            InlineStep::Descend(descent)
                        }
                        Ok(Step::Fields(..)) => {
                            unreachable!("begin_arguments never returns fields")
                        }
                        Err(error) => self.fail(error),
                    };
                }
                Some(DOT | LEFT_BRACKET | AS) => {
                    *input = after_decl;
                    expression
                }
                _ => {
                    *input = after_decl;
                    return InlineStep::Value(expression);
                }
            }
        } else if code.0 == CompactTokenKind::STRING_LITERAL {
            let source_span = start_input.current_source_span();
            let (value, rest) = match start_input.take_string_bytes() {
                Ok(parsed) => parsed,
                Err(error) => return self.fail(error),
            };
            let expression = syntax_trees
                .expressions
                .insert_spanned(ExpressionNode::String(value), source_span);
            *input = rest;
            let next_code = input.first_compact_kind().map(|kind| kind.0);
            if !matches!(
                next_code,
                Some(DOT | LEFT_PAREN | LEFT_BRACKET | COLON_COLON | AS)
            ) {
                return InlineStep::Value(expression);
            }
            expression
        } else if code.0 == TRUE || code.0 == FALSE {
            let source_span = start_input.current_source_span();
            let expression = syntax_trees
                .expressions
                .insert_spanned(ExpressionNode::Boolean(code.0 == TRUE), source_span);
            *input = start_input.after_raw_prefix(1);
            let next_code = input.first_compact_kind().map(|kind| kind.0);
            if !matches!(
                next_code,
                Some(DOT | LEFT_PAREN | LEFT_BRACKET | COLON_COLON | AS)
            ) {
                return InlineStep::Value(expression);
            }
            expression
        } else if let Some(integer_kind) = code.decode_integer_literal_kind() {
            let source_span = start_input.current_source_span();
            let spelling = start_input.first_spelling_str();
            match crate::literals::numbers::parse_integer_literal(spelling, integer_kind) {
                Ok(literal) => {
                    let expression = syntax_trees
                        .expressions
                        .insert_spanned(ExpressionNode::Integer(literal), source_span);
                    *input = start_input.after_raw_prefix(1);
                    let next_code = input.first_compact_kind().map(|kind| kind.0);
                    if !matches!(
                        next_code,
                        Some(DOT | LEFT_PAREN | LEFT_BRACKET | COLON_COLON | AS)
                    ) {
                        return InlineStep::Value(expression);
                    }
                    expression
                }
                Err(message) => {
                    return self.fail(ParseError::with_kind(
                        crate::ParseRefusalKind::InvalidIntegerLiteral,
                        message,
                        source_span,
                    ));
                }
            }
        } else if code.0 == LEFT_PAREN && self.inline_depth < MAX_INLINE_DEPTH {
            // Bounded-stack inline fast path for parenthesized expressions `(a + b)`.
            let inner = start_input.after_raw_prefix(1);
            let inner_depth = inner.depth();
            let mut deepened = match inner.deepen() {
                Ok(deepened_input) => deepened_input,
                Err(error) => return self.fail(error),
            };
            let frame_base = self.frames.len();
            let prev_inline_parent = self.inline_parent;
            let prev_inline_depth = self.inline_depth;
            self.inline_parent = InlineParent::Group {
                outer_op_base: self.inline_op_base,
            };
            self.inline_depth = prev_inline_depth + 1;
            let step = self.parse_expr_inline(
                syntax_trees,
                ExprMode::Full,
                context.grouped().boolean(),
                0,
                inner_depth,
                &mut deepened,
            );
            self.inline_parent = prev_inline_parent;
            self.inline_depth = prev_inline_depth;
            match step {
                InlineStep::Value(inner_expr) => {
                    const RIGHT_PAREN: u8 =
                        CompactTokenKind::encode_punctuation(PunctuationKind::RightParen);
                    if deepened.first_compact_kind().map(|kind| kind.0) == Some(RIGHT_PAREN) {
                        *input = deepened.after_raw_prefix(1);
                        let next_code = input.first_compact_kind().map(|kind| kind.0);
                        if !matches!(
                            next_code,
                            Some(DOT | LEFT_PAREN | LEFT_BRACKET | COLON_COLON | AS)
                        ) {
                            return InlineStep::Value(inner_expr);
                        }
                        inner_expr
                    } else {
                        // `(expr satisfies Trait::req)` or syntax error: resume Frame::Group.
                        match self.resume(syntax_trees, Frame::Group, inner_expr, deepened) {
                            Ok(Step::Value(expression, rest)) => {
                                *input = rest;
                                expression
                            }
                            Ok(Step::Descend(descent, rest)) => {
                                *input = rest;
                                return InlineStep::Descend(descent);
                            }
                            Ok(Step::Fields(..)) => unreachable!("group never returns fields"),
                            Err(error) => return self.fail(error),
                        }
                    }
                }
                InlineStep::Descend(descent) => {
                    // Inner expression suspended: place `Suffixes` then `Group` under its frames.
                    self.insert_frame_at(frame_base, Frame::Group);
                    self.insert_frame_at(
                        frame_base,
                        Frame::Suffixes {
                            context: PostfixContext {
                                expression: context,
                                stage: SuffixStage::AfterPrefixes,
                            },
                            source_start_token: start_input.token_position(),
                        },
                    );
                    *input = deepened;
                    return InlineStep::Descend(descent);
                }
                InlineStep::Error => return InlineStep::Error,
            }
        } else {
            return self.descend_postfix_slow(
                syntax_trees,
                PostfixContext {
                    expression: context,
                    stage: SuffixStage::AfterPrefixes,
                },
                input,
            );
        };

        // Fast inline `.member` loop before falling back to full `suffixes` for calls/indexes/casts.
        while input.first_compact_kind().map(|kind| kind.0) == Some(DOT) {
            match parse_member_suffix(syntax_trees, expression, *input) {
                Ok((next_expression, rest)) => {
                    expression = next_expression;
                    *input = rest;
                }
                Err(error) => return self.fail(error),
            }
        }

        let next_code = input.first_compact_kind().map(|kind| kind.0);
        if !matches!(
            next_code,
            Some(LEFT_PAREN | LEFT_BRACKET | COLON_COLON | AS)
        ) {
            return InlineStep::Value(expression);
        }

        let source_start = start_input.current_source_span();
        match self.suffixes(
            syntax_trees,
            PostfixContext {
                expression: context,
                stage: SuffixStage::AfterPrefixes,
            },
            expression,
            *input,
            source_start,
        ) {
            Ok(Step::Value(expression, rest)) => {
                *input = rest;
                InlineStep::Value(expression)
            }
            Ok(Step::Descend(descent, rest)) => {
                *input = rest;
                InlineStep::Descend(descent)
            }
            Ok(Step::Fields(..)) => unreachable!("suffixes never returns fields"),
            Err(error) => self.fail(error),
        }
    }

    #[inline(never)]
    fn descend_postfix_slow<'tokens, 'source>(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        context: PostfixContext,
        input: &mut Input<'tokens, 'source>,
    ) -> InlineStep {
        match self.descend_postfix(syntax_trees, context, *input) {
            Ok(Step::Value(expression, rest)) => {
                *input = rest;
                InlineStep::Value(expression)
            }
            Ok(Step::Descend(descent, rest)) => {
                *input = rest;
                InlineStep::Descend(descent)
            }
            Ok(Step::Fields(..)) => unreachable!("postfix never returns fields"),
            Err(error) => self.fail(error),
        }
    }

    #[inline(never)]
    fn descend_unary_with_prefix<'tokens, 'source>(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        context: ExpressionContext,
        input: &mut Input<'tokens, 'source>,
    ) -> InlineStep {
        const AT: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::At);
        const BANG: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Exclamation);
        const COLON_COLON: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::ColonColon);
        const LEFT_PAREN: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftParen);
        const LEFT_BRACKET: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftBracket);
        const LEFT_BRACE: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftBrace);
        const LESS: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Less);
        const DOT: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Dot);
        const AS: u8 = CompactTokenKind::encode_keyword(KeywordKind::As);

        let prefix_start = *input;
        if let Some(first_code) = prefix_start.first_compact_kind()
            && (first_code.0 == AT || first_code.0 == BANG)
        {
            let is_borrow = first_code.0 == AT;
            if !is_borrow
                || !context.allows_type_expression()
                || !crate::expressions::primary::starts_lifetime_reference_type(prefix_start)
            {
                let prefix_span = prefix_start.current_source_span();
                let after_op = prefix_start.restarted_after_first();
                let (access, cursor) = if is_borrow {
                    after_op.take_reference_access()
                } else {
                    (language_core::ReferenceAccess::Shared, after_op)
                };
                if cursor.first_compact_kind().map(|kind| kind.0)
                    == Some(CompactTokenKind::IDENTIFIER)
                    && !may_start_unary_prefix(
                        CompactTokenKind(CompactTokenKind::IDENTIFIER),
                        &cursor,
                    )
                {
                    let after_id = cursor.restarted_after_first();
                    let next_code = after_id.first_compact_kind().map(|kind| kind.0);
                    let can_fast_wrap = !matches!(
                        next_code,
                        Some(
                            COLON_COLON
                                | CompactTokenKind::STRING_LITERAL
                                | LEFT_PAREN
                                | LEFT_BRACKET
                        )
                    ) && !(context.allows_struct_literal()
                        && next_code == Some(LEFT_BRACE))
                        && !(context.allows_type_expression()
                            && (next_code == Some(LESS)
                                || (next_code == Some(CompactTokenKind::IDENTIFIER)
                                    && after_id.first_spelling_bytes() == Some(b"in"))))
                        && {
                            let mut probe = after_id;
                            let mut ok = true;
                            while probe.first_compact_kind().map(|kind| kind.0) == Some(DOT) {
                                let after_dot = probe.restarted_after_first();
                                if after_dot.first_compact_kind().map(|kind| kind.0)
                                    != Some(CompactTokenKind::IDENTIFIER)
                                {
                                    ok = false;
                                    break;
                                }
                                probe = after_dot.restarted_after_first();
                            }
                            ok && !matches!(
                                probe.first_compact_kind().map(|kind| kind.0),
                                Some(LEFT_PAREN | LEFT_BRACKET | COLON_COLON)
                            )
                        };
                    if can_fast_wrap {
                        let id_span = cursor.current_source_span();
                        let name = cursor.identifier_at(id_span);
                        let member = syntax_trees.expressions.append_identifier_path_member(name);
                        let mut target = syntax_trees.expressions.insert_spanned(
                            ExpressionNode::Name {
                                members: HandleSpan::from_parts(member, 1),
                                application: None,
                            },
                            id_span,
                        );
                        let mut rest = after_id;
                        while rest.first_compact_kind().map(|kind| kind.0) == Some(DOT) {
                            match parse_member_suffix(syntax_trees, target, rest) {
                                Ok((next_expr, next_rest)) => {
                                    target = next_expr;
                                    rest = next_rest;
                                }
                                Err(error) => return self.fail(error),
                            }
                        }
                        let tail_code = rest.first_compact_kind().map(|kind| kind.0);
                        debug_assert!(!matches!(
                            tail_code,
                            Some(LEFT_PAREN | LEFT_BRACKET | COLON_COLON)
                        ));
                        {
                            let wrapped = if is_borrow {
                                syntax_trees.expressions.insert_spanned(
                                    ExpressionNode::Borrow(
                                        syntax_trees::expression::TableBorrowExpression {
                                            target,
                                            access,
                                        },
                                    ),
                                    prefix_span,
                                )
                            } else {
                                syntax_trees.expressions.insert_spanned(
                                    ExpressionNode::Unary(
                                        syntax_trees::expression::TableUnaryExpression {
                                            operator:
                                                syntax_trees::expression::UnaryOperator::LogicalNot,
                                            operand: target,
                                        },
                                    ),
                                    prefix_span,
                                )
                            };
                            *input = rest;
                            if tail_code != Some(AS) {
                                return InlineStep::Value(wrapped);
                            }
                            return match self.suffixes(
                                syntax_trees,
                                PostfixContext {
                                    expression: context,
                                    stage: SuffixStage::AfterPrefixes,
                                },
                                wrapped,
                                rest,
                                prefix_span,
                            ) {
                                Ok(Step::Value(expression, after)) => {
                                    *input = after;
                                    InlineStep::Value(expression)
                                }
                                Ok(Step::Descend(descent, after)) => {
                                    *input = after;
                                    InlineStep::Descend(descent)
                                }
                                Ok(Step::Fields(..)) => {
                                    unreachable!("suffixes never returns fields")
                                }
                                Err(error) => self.fail(error),
                            };
                        }
                    }
                }
            }
        }
        let first_prefix = match take_unary_prefix(prefix_start, context) {
            Ok(prefix_entry) => prefix_entry,
            Err(error) => return self.fail(error),
        };
        let Some((first, mut cursor)) = first_prefix else {
            return self.descend_postfix_slow(
                syntax_trees,
                PostfixContext {
                    expression: context,
                    stage: SuffixStage::AfterPrefixes,
                },
                input,
            );
        };
        let source_start_token = prefix_start.token_position();
        let source_start = prefix_start.current_source_span();
        let base = self.prefixes.len();
        self.prefixes.push(first);
        while let Some(code) = cursor.first_compact_kind()
            && may_start_unary_prefix(code, &cursor)
        {
            match take_unary_prefix(cursor, context) {
                Ok(Some((prefix, rest))) => {
                    self.prefixes.push(prefix);
                    cursor = rest;
                }
                Ok(None) => break,
                Err(error) => return self.fail(error),
            }
        }
        let frame_base = self.frames.len();
        match self.descend_postfix(
            syntax_trees,
            PostfixContext {
                expression: context,
                stage: SuffixStage::BeforePrefixes,
            },
            cursor,
        ) {
            Ok(Step::Value(mut expression, rest)) => {
                while self.prefixes.len() > base {
                    let prefix = self.prefixes.pop().expect("prefix above its base");
                    match apply_unary_prefix(syntax_trees, expression, prefix) {
                        Ok(applied) => expression = applied,
                        Err(error) => return self.fail(error),
                    }
                }
                match self.suffixes(
                    syntax_trees,
                    PostfixContext {
                        expression: context,
                        stage: SuffixStage::AfterPrefixes,
                    },
                    expression,
                    rest,
                    source_start,
                ) {
                    Ok(Step::Value(expression, rest)) => {
                        *input = rest;
                        InlineStep::Value(expression)
                    }
                    Ok(Step::Descend(descent, rest)) => {
                        *input = rest;
                        InlineStep::Descend(descent)
                    }
                    Ok(Step::Fields(..)) => unreachable!("suffixes never returns fields"),
                    Err(error) => self.fail(error),
                }
            }
            Ok(Step::Descend(descent, next)) => {
                self.insert_frame_at(
                    frame_base,
                    Frame::Unary {
                        base: base as u32,
                        context,
                        source_start_token,
                    },
                );
                *input = next;
                InlineStep::Descend(descent)
            }
            Ok(Step::Fields(..)) => unreachable!("postfix never returns fields"),
            Err(error) => self.fail(error),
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
        let frame_base = self.frames.len();
        match self.primary(syntax_trees, input, context.expression)? {
            Step::Value(expression, rest) => {
                self.suffixes(syntax_trees, context, expression, rest, first_span)
            }
            Step::Descend(descent, next) => {
                self.insert_frame_at(
                    frame_base,
                    Frame::Suffixes {
                        context,
                        source_start_token,
                    },
                );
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
                    mode,
                    context,
                    flags,
                    depth,
                    base as usize,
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
                        self.frames.push(Frame::Arguments(context));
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

    /// Postfix calls, indexes, member projections and casts, applied left
    /// to right to the operand parsed so far.
    #[inline]
    fn suffixes<'tokens, 'source>(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        context: PostfixContext,
        mut expression: ExpressionHandle,
        mut input: Input<'tokens, 'source>,
        source_start: SourceSpan,
    ) -> StepResult<'tokens, 'source> {
        const COLON_COLON: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::ColonColon);
        const LEFT_PAREN: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftParen);
        const LEFT_BRACKET: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftBracket);
        const DOT: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Dot);
        const AS: u8 = CompactTokenKind::encode_keyword(KeywordKind::As);

        while let Some(code) = input.first_compact_kind() {
            match code.0 {
                COLON_COLON if input.at_expression_arguments() => {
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
                LEFT_PAREN => {
                    let after_open = input.after_raw_prefix(1);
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
                LEFT_BRACKET => {
                    let operator_span = input.current_source_span();
                    let input = input.after_raw_prefix(1);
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
                    if self.inline_depth < MAX_INLINE_DEPTH {
                        let index_depth = input.depth();
                        let mut cursor = input.deepen()?;
                        let frame_base = self.frames.len();
                        let index_base = self.pending_indexes.len();
                        let prev_inline_parent = self.inline_parent;
                        let prev_inline_depth = self.inline_depth;
                        self.inline_parent = InlineParent::Isolated;
                        self.inline_depth = prev_inline_depth + 1;
                        let step = self.parse_expr_inline(
                            syntax_trees,
                            ExprMode::Full,
                            context.expression.value().boolean(),
                            0,
                            index_depth,
                            &mut cursor,
                        );
                        self.inline_parent = prev_inline_parent;
                        self.inline_depth = prev_inline_depth;
                        match step {
                            InlineStep::Value(index_value) => {
                                if let Some(end_inclusive) = range_separator(&cursor) {
                                    return self.range_end(
                                        syntax_trees,
                                        site,
                                        index_value,
                                        end_inclusive,
                                        cursor,
                                    );
                                }
                                return self.finish_index(syntax_trees, site, index_value, cursor);
                            }
                            InlineStep::Descend(descent) => {
                                self.pending_indexes.insert(index_base, site);
                                self.insert_frame_at(frame_base, Frame::IndexStart);
                                return Ok(Step::Descend(descent, cursor));
                            }
                            InlineStep::Error => return Err(self.take_error()),
                        }
                    }
                    self.pending_indexes.push(site);
                    self.frames.push(Frame::IndexStart);
                    return Ok(Step::Descend(
                        Descent::Expression(context.expression.value()),
                        input,
                    ));
                }
                DOT => {
                    (expression, input) = parse_member_suffix(syntax_trees, expression, input)?;
                    continue;
                }
                // Accesses form the operand before its prefixes. A cast then
                // applies to that completed operand, including a formed borrow.
                AS if context.stage == SuffixStage::AfterPrefixes => {
                    (expression, input) = parse_cast_suffix(syntax_trees, expression, input)?;
                    continue;
                }
                _ => break,
            }
        }
        Ok(Step::Value(expression, input))
    }

    /// The separator after an index start (or right after `[`) makes the
    /// index a range; parse its optional end.
    fn range_end<'tokens, 'source>(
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
        self.pending_indexes.push(site);
        self.frames.push(Frame::IndexEnd {
            start,
            end_inclusive,
        });
        Ok(Step::Descend(
            Descent::Expression(site.context.expression.value()),
            input,
        ))
    }

    fn finish_index<'tokens, 'source>(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        site: IndexSite,
        index: ExpressionHandle,
        input: Input<'tokens, 'source>,
    ) -> StepResult<'tokens, 'source> {
        const COLON_COLON: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::ColonColon);
        const LEFT_PAREN: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftParen);
        const LEFT_BRACKET: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftBracket);
        const DOT: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Dot);
        const AS: u8 = CompactTokenKind::encode_keyword(KeywordKind::As);

        let input = input.take_punctuation(PunctuationKind::RightBracket, "]")?;
        let expression = syntax_trees.expressions.insert_spanned(
            ExpressionNode::Indexed(TableIndexedExpression {
                collection: site.collection,
                index,
            }),
            site.operator_span,
        );
        if matches!(
            input.first_compact_kind().map(|kind| kind.0),
            Some(DOT | LEFT_PAREN | LEFT_BRACKET | COLON_COLON | AS)
        ) {
            self.suffixes(
                syntax_trees,
                site.context,
                expression,
                input,
                site.source_start,
            )
        } else {
            Ok(Step::Value(expression, input))
        }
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

    fn finish_array_literal<'tokens, 'source>(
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
    fn begin_arguments<'tokens, 'source>(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        context: ExpressionContext,
        purpose: ArgumentsPurpose,
        mut input: Input<'tokens, 'source>,
        source_start: SourceSpan,
    ) -> StepResult<'tokens, 'source> {
        const RIGHT_PAREN: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::RightParen);
        const SEMICOLON: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Semicolon);
        const COMMA: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Comma);

        let frame = ArgumentsFrame {
            source_start,
            value_base: self.pending_values.len(),
            purpose,
        };
        if matches!(
            input.first_compact_kind().map(|kind| kind.0),
            Some(RIGHT_PAREN | SEMICOLON)
        ) {
            return self.finish_arguments(syntax_trees, frame, input);
        }

        let context = context.value();
        // O(1)-stack inline fast path for flat calls `foo(a, b, c)` whose arguments
        // do not suspend onto the heap frame stack.
        if self.inline_depth < MAX_INLINE_DEPTH {
            let argument_context = context.boolean();
            loop {
                let argument_depth = input.depth();
                let mut cursor = input.deepen()?;
                let frame_base = self.frames.len();
                let call_base = self.pending_calls.len();
                let prev_inline_parent = self.inline_parent;
                let prev_inline_depth = self.inline_depth;
                self.inline_parent = InlineParent::Isolated;
                self.inline_depth = prev_inline_depth + 1;
                let step = self.parse_expr_inline(
                    syntax_trees,
                    ExprMode::Full,
                    argument_context,
                    0,
                    argument_depth,
                    &mut cursor,
                );
                self.inline_parent = prev_inline_parent;
                self.inline_depth = prev_inline_depth;
                match step {
                    InlineStep::Value(argument_value) => {
                        self.pending_values.push(argument_value);
                        if cursor.first_compact_kind().map(|kind| kind.0) == Some(COMMA) {
                            let next = cursor.after_raw_prefix(1);
                            if next.first_compact_kind().map(|kind| kind.0) != Some(RIGHT_PAREN) {
                                input = next;
                                continue;
                            }
                            cursor = next;
                        }
                        return self.finish_arguments(syntax_trees, frame, cursor);
                    }
                    InlineStep::Descend(descent) => {
                        let call_len = self.pending_calls.len();
                        self.pending_calls.push(frame);
                        if call_base < call_len {
                            self.pending_calls[call_base..=call_len].rotate_right(1);
                        }
                        self.insert_frame_at(frame_base, Frame::Arguments(context));
                        return Ok(Step::Descend(descent, cursor));
                    }
                    InlineStep::Error => return Err(self.take_error()),
                }
            }
        }

        self.pending_calls.push(frame);
        self.frames.push(Frame::Arguments(context));
        Ok(Step::Descend(Descent::Expression(context), input))
    }

    fn finish_arguments<'tokens, 'source>(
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
                const COLON_COLON: u8 =
                    CompactTokenKind::encode_punctuation(PunctuationKind::ColonColon);
                const LEFT_PAREN: u8 =
                    CompactTokenKind::encode_punctuation(PunctuationKind::LeftParen);
                const LEFT_BRACKET: u8 =
                    CompactTokenKind::encode_punctuation(PunctuationKind::LeftBracket);
                const DOT: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Dot);
                const AS: u8 = CompactTokenKind::encode_keyword(KeywordKind::As);
                if matches!(
                    input.first_compact_kind().map(|kind| kind.0),
                    Some(DOT | LEFT_PAREN | LEFT_BRACKET | COLON_COLON | AS)
                ) {
                    self.suffixes(syntax_trees, context, expression, input, frame.source_start)
                } else {
                    Ok(Step::Value(expression, input))
                }
            }
            ArgumentsPurpose::AppliedRequirement {
                receiver,
                target,
                machine_arguments,
            } => {
                let call = syntax_trees.expressions.insert_spanned(
                    ExpressionNode::Call(Box::new(TableCallExpression {
                        callee: ExpressionHandle::invalid(),
                        receiver,
                        target,
                        target_is_static: true,
                        lifetime_arguments: machine_arguments.lifetimes,
                        machine_arguments: machine_arguments.arguments,
                        arguments,
                        evidence_arguments,
                        operational_acknowledgement: Default::default(),
                    })),
                    source,
                );
                Ok(Step::Value(call, input))
            }
        }
    }

    /// A bare type application can be a side of an equality. Parentheses may
    /// enclose that side; a call's arguments or an index start a separate operand.
    fn is_equality_operand<'tokens, 'source>(&self, mut rest: Input<'tokens, 'source>) -> bool {
        let equality_follows = |input: Input<'_, '_>| {
            input.at_punctuation(PunctuationKind::EqualEqual)
                || input.at_punctuation(PunctuationKind::ExclamationEqual)
        };
        if equality_follows(rest) {
            return true;
        }
        if self.operators.len() > self.inline_op_base {
            return self.operators.last().is_some_and(|pending| {
                matches!(
                    pending.operator,
                    BinaryOperator::Equal | BinaryOperator::NotEqual
                )
            });
        }
        match self.inline_parent {
            InlineParent::None => {}
            InlineParent::Isolated => return false,
            InlineParent::Group { outer_op_base } => {
                if rest.at_punctuation(PunctuationKind::RightParen) {
                    rest = rest
                        .take_punctuation(PunctuationKind::RightParen, ")")
                        .expect("group closer");
                }
                if equality_follows(rest) {
                    return true;
                }
                if self.operators.len() > outer_op_base {
                    return self.operators.last().is_some_and(|pending| {
                        matches!(
                            pending.operator,
                            BinaryOperator::Equal | BinaryOperator::NotEqual
                        )
                    });
                }
            }
        }
        for frame in self.frames.iter().rev() {
            if equality_follows(rest) {
                return true;
            }
            match frame {
                Frame::Expr { base, .. } if self.operators.len() > *base as usize => {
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
                | Frame::IndexStart
                | Frame::IndexEnd { .. }
                | Frame::ArrayLiteral { .. }
                | Frame::StructLiteral
                | Frame::Match
                | Frame::DestructureField => return false,
                Frame::Expr { .. }
                | Frame::Unary { .. }
                | Frame::Suffixes { .. }
                | Frame::Group => {}
            }
        }
        equality_follows(rest)
    }

    fn primary<'tokens, 'source>(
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
                let bytes = input.spelling(first).as_bytes();
                if matches!(
                    (bytes.len(), bytes.first().copied()),
                    (10, Some(b'z')) | (5, Some(b'u' | b's'))
                ) {
                    match input.spelling(first) {
                        "zero_value" => {
                            let after_name = input.take_contextual("zero_value")?;
                            if after_name.at_expression_arguments() {
                                let after_separator = after_name
                                    .take_punctuation(PunctuationKind::ColonColon, "::")?;
                                let after_less =
                                    after_separator.take_punctuation(PunctuationKind::Less, "<")?;
                                let (type_reference, rest) =
                                    parse_type_reference_handle(syntax_trees, after_less)?;
                                let rest = rest.take_punctuation(PunctuationKind::Greater, ">")?;
                                let rest =
                                    rest.take_punctuation(PunctuationKind::LeftParen, "(")?;
                                let rest =
                                    rest.take_punctuation(PunctuationKind::RightParen, ")")?;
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
                    self.pending_matches.push(state);
                    self.frames.push(Frame::Match);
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
                        byte_start: byte_start as u32,
                        value_base: value_base as u32,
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
    #[inline]
    fn primary_identifier_head<'tokens, 'source>(
        &mut self,
        syntax_trees: &mut SyntaxTrees,
        input: Input<'tokens, 'source>,
        source_span: SourceSpan,
        context: ExpressionContext,
    ) -> StepResult<'tokens, 'source> {
        const COLON_COLON: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::ColonColon);
        const LESS: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Less);
        const LEFT_BRACE: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftBrace);

        let after_first = input.restarted_after_first();
        let next_code = after_first.first_compact_kind().map(|kind| kind.0);
        if next_code == Some(COLON_COLON)
            && (after_first.at_path_member() || after_first.at_expression_arguments())
        {
            return self.primary_path_head(syntax_trees, input, context);
        }
        let name = input.identifier_at(source_span);
        if context.allows_type_expression()
            && ((next_code == Some(LESS)
                && crate::token_input::delimiters::closing_angle(
                    after_first.compact_kinds(),
                    if context.allows_struct_literal() {
                        crate::token_input::delimiters::BraceRole::OperandGroup
                    } else {
                        crate::token_input::delimiters::BraceRole::BodyBoundary
                    },
                )
                .is_some())
                || (next_code == Some(CompactTokenKind::IDENTIFIER)
                    && after_first.first_spelling_bytes() == Some(b"in")))
            && let Some((type_reference, after_type)) = try_generic_type_operand(
                syntax_trees,
                input,
                !context.allows_struct_literal(),
                |after_type| self.is_equality_operand(after_type),
            )
        {
            let expression = syntax_trees.expressions.insert_spanned(
                ExpressionNode::TypeExpression(type_reference),
                input.source_span_until(after_type),
            );
            return Ok(Step::Value(expression, after_type));
        }
        if context.allows_struct_literal() && next_code == Some(LEFT_BRACE) {
            return self.begin_struct_literal(
                syntax_trees,
                context,
                after_first,
                name,
                TypeReferenceHandle::invalid(),
            );
        }
        let member = syntax_trees.expressions.append_identifier_path_member(name);
        let expression = syntax_trees.expressions.insert_spanned(
            ExpressionNode::Name {
                members: HandleSpan::from_parts(member, 1),
                application: None,
            },
            source_span,
        );
        Ok(Step::Value(expression, after_first))
    }

    fn primary_path_head<'tokens, 'source>(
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
            && ((input.at_punctuation(PunctuationKind::Less)
                && crate::token_input::delimiters::closing_angle(
                    input.compact_kinds(),
                    if context.allows_struct_literal() {
                        crate::token_input::delimiters::BraceRole::OperandGroup
                    } else {
                        crate::token_input::delimiters::BraceRole::BodyBoundary
                    },
                )
                .is_some())
                || input.at_contextual("in"))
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

        let expression = syntax_trees.expressions.insert_spanned(
            ExpressionNode::Name {
                members: path,
                application: None,
            },
            start.source_span_until(input),
        );
        Ok(Step::Value(expression, input))
    }

    fn begin_struct_literal<'tokens, 'source>(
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
    fn struct_literal_fields<'tokens, 'source>(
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
            const DOT_DOT: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::DotDot);
            const RIGHT_BRACE: u8 =
                CompactTokenKind::encode_punctuation(PunctuationKind::RightBrace);
            const COMMA: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Comma);

            if self.inline_depth < MAX_INLINE_DEPTH {
                let field_context = frame.context.boolean();
                loop {
                    let (qualifier, name, rest) = input.take_field_name(FieldSite::Literal)?;
                    let value_start = rest.take_punctuation(PunctuationKind::Colon, ":")?;
                    let value_depth = value_start.depth();
                    let mut cursor = value_start.deepen()?;
                    let field_index = self.pending_fields.len();
                    self.pending_fields.push(TableStructLiteralField {
                        qualifier,
                        name,
                        value: ExpressionHandle::invalid(),
                    });
                    let frame_base = self.frames.len();
                    let struct_base = self.pending_structs.len();
                    let prev_inline_parent = self.inline_parent;
                    let prev_inline_depth = self.inline_depth;
                    self.inline_parent = InlineParent::Isolated;
                    self.inline_depth = prev_inline_depth + 1;
                    let step = self.parse_expr_inline(
                        syntax_trees,
                        ExprMode::Full,
                        field_context,
                        0,
                        value_depth,
                        &mut cursor,
                    );
                    self.inline_parent = prev_inline_parent;
                    self.inline_depth = prev_inline_depth;
                    match step {
                        InlineStep::Value(field_value) => {
                            debug_assert_eq!(self.pending_fields.len(), field_index + 1);
                            self.pending_fields[field_index].value = field_value;
                            if cursor.first_compact_kind().map(|kind| kind.0) == Some(COMMA) {
                                cursor = cursor.after_raw_prefix(1);
                            }
                            let next_code = cursor.first_compact_kind().map(|kind| kind.0);
                            if next_code == Some(RIGHT_BRACE) {
                                input = cursor;
                                break;
                            }
                            if next_code == Some(DOT_DOT) {
                                return self.struct_literal_fields(syntax_trees, frame, cursor);
                            }
                            input = cursor;
                        }
                        InlineStep::Descend(descent) => {
                            self.pending_structs.insert(struct_base, frame);
                            self.insert_frame_at(frame_base, Frame::StructLiteral);
                            return Ok(Step::Descend(descent, cursor));
                        }
                        InlineStep::Error => return Err(self.take_error()),
                    }
                }
            } else {
                let (qualifier, name, rest) = input.take_field_name(FieldSite::Literal)?;
                let input = rest.take_punctuation(PunctuationKind::Colon, ":")?;
                self.pending_fields.push(TableStructLiteralField {
                    qualifier,
                    name,
                    value: ExpressionHandle::invalid(),
                });
                let context = frame.context;
                self.pending_structs.push(frame);
                self.frames.push(Frame::StructLiteral);
                return Ok(Step::Descend(Descent::Expression(context), input));
            }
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
        let expression = syntax_trees
            .expressions
            .insert_struct_literal_expression(literal, source);
        Ok(Step::Value(expression, input.after_raw_prefix(1)))
    }

    fn match_value<'tokens, 'source>(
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
                            self.pending_matches.push(state);
                            self.frames.push(Frame::Match);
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

    fn match_arms<'tokens, 'source>(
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
                self.pending_matches.push(state);
                self.frames.push(Frame::Match);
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

    fn match_after_pattern<'tokens, 'source>(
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
        self.pending_matches.push(state);
        self.frames.push(Frame::Match);
        Ok(Step::Descend(
            Descent::Expression(ExpressionContext::Default),
            rest,
        ))
    }

    fn match_arm<'tokens, 'source>(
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
    fn destructure_fields<'tokens, 'source>(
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
                self.pending_destructure_members.push(member);
                self.frames.push(Frame::DestructureField);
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
