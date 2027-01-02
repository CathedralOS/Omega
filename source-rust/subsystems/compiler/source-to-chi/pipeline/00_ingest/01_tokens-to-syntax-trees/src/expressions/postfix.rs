// Postfix expression suffixes (call argument lanes, member projections, casts,
// range separators) and static argument / name-selection parsing.

use crate::errors::parse_error::ParseError;
use crate::expressions::operators::is_arithmetic_infix_punctuation;
use crate::expressions::primary::{RequirementHead, applied_requirement_member};
use crate::token_input::cursor::{FieldSite, Input, ParseResult};
use crate::types::references::parse_cast_target_type_reference_handle;
use arena::HandleSpan;
use language_core::cast_form::{CastEntry, CastEntryKind, CastForm};
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{
    ExpressionHandle, ExpressionNode, StaticMachineArgument, StaticSymbolApplication,
    TableCallExpression, TableCastExpression, TableMemberExpression,
};
use tokens::{KeywordKind, PunctuationKind};

use crate::types::references::parse_domain_argument_handles;
use numerics::arithmetic::ArithmeticDomain;
use syntax_trees::identifier::Identifier;

/// The end of a call's argument list once its value arguments are
/// parsed: the optional `;` evidence lane, then the closing `)`.
#[inline]
pub(crate) fn finish_argument_lanes<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    mut input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, (HandleSpan<Identifier>, source_text::SourceSpan)> {
    const RIGHT_PAREN: u8 =
        tokens::CompactTokenKind::encode_punctuation(PunctuationKind::RightParen);
    const SEMICOLON: u8 = tokens::CompactTokenKind::encode_punctuation(PunctuationKind::Semicolon);
    let first_code = input.first_compact_kind().map(|kind| kind.0);
    if first_code == Some(RIGHT_PAREN) {
        let closing = input.current_source_span();
        return Ok(((HandleSpan::empty(), closing), input.after_raw_prefix(1)));
    }
    if first_code != Some(SEMICOLON) {
        let rest = input.take_punctuation(PunctuationKind::RightParen, ")")?;
        return Ok(((HandleSpan::empty(), input.current_source_span()), rest));
    }
    input = input.take_punctuation(PunctuationKind::Semicolon, ";")?;
    if input.at_punctuation(PunctuationKind::RightParen) {
        return Err(
            input.error_here("the `;` call-lane separator must be followed by an evidence term")
        );
    }

    // Only identifiers can occur here, so no nested expression can interrupt the span.
    let mut rest = input;
    let evidence = syntax_trees
        .expressions
        .try_insert_evidence_arguments(|terms| {
            loop {
                let (term, tail) = input.take_identifier()?;
                terms.insert(term);
                input = tail;
                let Some(next) = input.take_comma()? else {
                    break;
                };
                input = next;
                if input.at_punctuation(PunctuationKind::RightParen) {
                    break;
                }
            }
            rest = input.take_punctuation(PunctuationKind::RightParen, ")")?;
            Ok(())
        })?;
    Ok(((evidence, input.current_source_span()), rest))
}

#[inline]
pub(crate) fn parse_member_suffix<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    mut expression: ExpressionHandle,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, ExpressionHandle> {
    let mut access_source_span = input.current_source_span();
    let after_dot = input.after_raw_prefix(1);
    let (qualifier, member, rest) = after_dot.take_field_name(FieldSite::Member)?;
    access_source_span.span.end = member.source_span().span.end;

    let member_span = member.source_span();
    expression = syntax_trees.expressions.insert_member_expression(
        TableMemberExpression {
            receiver: expression,
            access_source_span,
            qualifier: qualifier.map(std::sync::Arc::new),
            member,
            position: None,
            case_variant: None,
        },
        member_span,
    );
    Ok((expression, rest))
}

/// A cast written after the operand parsed so far, starting at `as`.
pub(crate) fn parse_cast_suffix<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    mut expression: ExpressionHandle,
    mut input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, ExpressionHandle> {
    let cast_source = input.current_source_span();
    input = input.take_keyword(KeywordKind::As, "as")?;
    if let Some(kind) = cast_entry_kind(input) {
        return parse_cast_entries(syntax_trees, expression, input, kind, false, false);
    }
    if input.at_punctuation(PunctuationKind::LeftBracket) {
        let elements = input.take_punctuation(PunctuationKind::LeftBracket, "[")?;
        if let Some(kind) = cast_entry_kind(elements) {
            (expression, input) =
                parse_cast_entries(syntax_trees, expression, elements, kind, false, true)?;
            input = input.take_punctuation(PunctuationKind::RightBracket, "]")?;
            return Ok((expression, input));
        }
    }
    let mut form = CastForm::Value;
    if input.at_punctuation(PunctuationKind::At) {
        input = input.take_punctuation(PunctuationKind::At, "@")?;
        let (access, rest) = input.take_reference_access();
        input = rest;
        form = CastForm::Recast(access);
    }
    let target_start = input;
    let (target_type, rest) = parse_cast_target_type_reference_handle(syntax_trees, input)?;
    let mut target_label = HandleSpan::empty();
    syntax_trees
        .expressions
        .append_identifier_path_member_to_span(
            &mut target_label,
            target_start.cast_label_until(rest),
        );
    input = rest;
    let mut semantic_domain = arena::HandleSpan::empty();
    let mut semantic_domain_arguments = arena::HandleSpan::empty();
    if input.at_contextual("in") {
        if !form.is_recast() {
            return Err(input.error_here(
                "cast syntax `as T in D` has been removed; use `as +D` to add a domain, or `as T +D` to also change the base type",
            ));
        }
        let after_in = input.take_contextual("in")?;
        let (domain_name, rest) = crate::types::references::parse_static_name(after_in)?;
        syntax_trees
            .expressions
            .append_identifier_path_member_to_span(&mut semantic_domain, domain_name);
        (semantic_domain_arguments, input) = parse_domain_argument_handles(syntax_trees, rest)?;
    }
    expression = syntax_trees.expressions.insert_cast_expression(
        TableCastExpression {
            value: expression,
            target_type,
            target_label,
            domain: ArithmeticDomain::Exact,
            semantic_domain,
            semantic_domain_arguments,
            form,
        },
        cast_source,
    );
    if let Some(kind) = cast_entry_kind(input) {
        if form.is_recast() {
            return Err(
                input.error_here("a recast re-views a place's bytes and takes no domain entries")
            );
        }
        (expression, input) =
            parse_cast_entries(syntax_trees, expression, input, kind, true, false)?;
    }
    Ok((expression, input))
}

fn cast_entry_kind(input: Input<'_, '_>) -> Option<CastEntryKind> {
    match input.first_punctuation()? {
        PunctuationKind::Plus => Some(CastEntryKind::Add),
        PunctuationKind::Minus => Some(CastEntryKind::Remove),
        PunctuationKind::Equal => Some(CastEntryKind::Keep),
        PunctuationKind::PlusWrapping
        | PunctuationKind::PlusSaturating
        | PunctuationKind::PlusTrapping
        | PunctuationKind::PlusEqual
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
        | PunctuationKind::Tilde => None,
    }
}

// The run of `=D`, `-D` and `+D` entries after `as` (domains.md,
// "Grouping"). A `+` or `-` here always begins an entry, so no name lookup
// is needed and arithmetic on a cast result takes parentheses. Each entry
// becomes its own cast node over the previous one, because a cast node
// names one domain; typing accounts for the run as one simultaneous cast.
fn parse_cast_entries<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    mut expression: ExpressionHandle,
    mut input: Input<'tokens, 'source>,
    mut kind: CastEntryKind,
    after_carrier: bool,
    slice_element: bool,
) -> ParseResult<'tokens, 'source, ExpressionHandle> {
    let mut first = true;
    loop {
        let sign = kind.sign();
        if after_carrier && kind != CastEntryKind::Add {
            return Err(input.error_here(format!(
                    "type cast `as T` can only add domains; put `{sign}` in a domain cast first (`value as -D as T +D`), or parenthesize arithmetic: `(value as T) {sign} ...`",
                )));
        }
        let entry_start = input;
        let entry_source = input.current_source_span();
        let after_sign = match kind {
            CastEntryKind::Add => input.take_punctuation(PunctuationKind::Plus, "+")?,
            CastEntryKind::Remove => input.take_punctuation(PunctuationKind::Minus, "-")?,
            CastEntryKind::Keep => input.take_punctuation(PunctuationKind::Equal, "=")?,
        };
        if !after_sign.at_path_head() {
            return Err(after_sign.error_here(format!(
                    "`{sign}` after a cast starts a domain entry like `{sign}Km` and expects a domain path; parenthesize the cast for arithmetic: `(value as T) {sign} ...`",
                )));
        }
        let (domain_name, rest) = crate::types::references::parse_static_name(after_sign)?;
        // Every entry names a domain path. Name resolution decides whether
        // `+Wrapping` is the package's own domain or core's arithmetic policy.
        let mut semantic_domain = arena::HandleSpan::empty();
        syntax_trees
            .expressions
            .append_identifier_path_member_to_span(&mut semantic_domain, domain_name);
        let (semantic_domain_arguments, rest) = parse_domain_argument_handles(syntax_trees, rest)?;
        input = rest;
        let mut target_label = HandleSpan::empty();
        syntax_trees
            .expressions
            .append_identifier_path_member_to_span(
                &mut target_label,
                entry_start.cast_label_until(input),
            );
        // Typing replaces this placeholder with the operand's carrier.
        let target_type = syntax_trees.type_references.insert_unit();
        expression = syntax_trees.expressions.insert_cast_expression(
            TableCastExpression {
                value: expression,
                target_type,
                target_label,
                // Name resolution sets core's policy here when no declared
                // domain of the written name is visible.
                domain: ArithmeticDomain::Exact,
                semantic_domain,
                semantic_domain_arguments,
                form: CastForm::Entry(CastEntry {
                    kind,
                    first,
                    after_carrier,
                    slice_element,
                }),
            },
            Default::default(),
        );
        // Each entry reports at its own sign, not at the shared `as`.
        syntax_trees
            .expressions
            .set_source_span(expression, entry_source);
        let Some(next_kind) = cast_entry_kind(input) else {
            return Ok((expression, input));
        };
        kind = next_kind;
        first = false;
    }
}

pub(crate) fn range_separator(input: &Input<'_, '_>) -> Option<bool> {
    match input.first_punctuation()? {
        PunctuationKind::DotDotEqual => Some(true),
        PunctuationKind::DotDot => Some(false),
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
        | PunctuationKind::Tilde => None,
    }
}

pub(crate) fn take_range_separator<'tokens, 'source>(
    input: Input<'tokens, 'source>,
    end_inclusive: bool,
) -> Result<Input<'tokens, 'source>, ParseError> {
    if end_inclusive {
        input.take_punctuation(PunctuationKind::DotDotEqual, "..=")
    } else {
        input.take_punctuation(PunctuationKind::DotDot, "..")
    }
}

#[derive(Default)]
pub(crate) struct StaticCallArguments {
    pub lifetimes: std::sync::Arc<[Identifier]>,
    pub arguments: std::sync::Arc<[StaticMachineArgument]>,
}

pub(crate) fn build_call_expression_handle(
    syntax_trees: &mut SyntaxTrees,
    expression: ExpressionHandle,
    static_arguments: StaticCallArguments,
    arguments: HandleSpan<ExpressionHandle>,
    evidence_arguments: HandleSpan<Identifier>,
    source: source_text::SourceSpan,
) -> Result<ExpressionHandle, ParseError> {
    let callee = expression;
    let has_machine_arguments = !static_arguments.arguments.is_empty();
    let (target, receiver, target_is_static) = match syntax_trees.expressions.expression(callee) {
        ExpressionNode::Name {
            members,
            application: None,
        } => call_path_target_and_receiver(syntax_trees, *members, has_machine_arguments)
            .ok_or_else(|| ParseError::at_source_span("missing call target", source))?,
        ExpressionNode::Name {
            application: Some(_),
            ..
        } => {
            return Err(ParseError::with_kind(
                diagnostics::ParseRefusalKind::NonCallableDescription,
                "a declaration description is not an executable callable value",
                source,
            ));
        }
        ExpressionNode::Member(member_handle) => {
            let member = syntax_trees.expressions.member(*member_handle);
            let target = member.member.clone();
            let mut receiver = member.receiver;
            if has_machine_arguments
                && receiver.is_valid()
                && let ExpressionNode::Name {
                    members,
                    application: None,
                } = syntax_trees.expressions.expression(receiver)
                && let Some(projection) = spell_test_group_facet(syntax_trees, &target, *members)
            {
                receiver = projection;
            }
            (target, receiver, false)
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
        | ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::Indexed(_)
        | ExpressionNode::Integer(_)
        | ExpressionNode::Membership(_)
        | ExpressionNode::Borrow(_)
        | ExpressionNode::Range(_)
        | ExpressionNode::RequirementBinding(_)
        | ExpressionNode::StructLiteral(_)
        | ExpressionNode::String(_)
        | ExpressionNode::Unary(_)
        | ExpressionNode::TypeExpression(_)
        | ExpressionNode::ZeroValue(_) => (
            Identifier::new("$callable", syntax_trees.expressions.source_span(callee)),
            ExpressionHandle::invalid(),
            false,
        ),
    };
    let call = TableCallExpression {
        callee,
        receiver,
        target,
        target_is_static,
        is_runtime_invoke: false,
        lifetime_arguments: static_arguments.lifetimes,
        machine_arguments: static_arguments.arguments,
        arguments,
        evidence_arguments,
        operational_acknowledgement: Default::default(),
    };
    Ok(syntax_trees.expressions.insert_spanned(
        ExpressionNode::Call(syntax_trees::expression::CallRow::new(call)),
        source,
    ))
}

/// The `::<...>` before a call's `(`. Its own `>` closes the list, and it is
/// a static argument list only when a `(` follows; the list is parsed only
/// after its end is found to have one.
pub(crate) fn try_parse_static_machine_arguments<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> Result<Option<(StaticCallArguments, Input<'tokens, 'source>)>, ParseError> {
    if !input.at_expression_arguments() {
        return Ok(None);
    }
    let input = input.take_punctuation(PunctuationKind::ColonColon, "::")?;
    if !input
        .after_static_argument_list()
        .is_some_and(|after| after.at_punctuation(PunctuationKind::LeftParen))
    {
        return Ok(None);
    }
    let checkpoint = syntax_trees.append_checkpoint();
    let parsed = parse_static_argument_list(syntax_trees, input);
    if let Ok(Some((_, rest))) = &parsed
        && rest.at_punctuation(PunctuationKind::LeftParen)
    {
        return parsed;
    }
    syntax_trees.rewind_appended(checkpoint);
    if let Err(error) = parsed
        && error.kind == crate::ParseRefusalKind::RetiredSyntax
    {
        return Err(error);
    }
    Ok(None)
}

// Names and applied members have the same scoped syntax in static operands
// and type positions. Keep each application's arguments on its own path
// component; namespace resolution later decides whether it names a type,
// requirement, or executable selection. Operand delimiters belong to the caller.
pub(crate) fn parse_static_name_selection<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> Result<Option<(StaticMachineArgument, Input<'tokens, 'source>)>, ParseError> {
    parse_name_selection(syntax_trees, input, SelectionPosition::Type)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum SelectionPosition {
    Expression,
    Type,
    Argument,
}

pub(crate) fn parse_name_selection<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    position: SelectionPosition,
) -> Result<Option<(StaticMachineArgument, Input<'tokens, 'source>)>, ParseError> {
    let Some((member_count, _)) = input.after_static_path() else {
        return Ok(None);
    };
    parse_measured_selection(syntax_trees, input, position, member_count)
}

fn parse_measured_selection<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    position: SelectionPosition,
    member_count: usize,
) -> Result<Option<(StaticMachineArgument, Input<'tokens, 'source>)>, ParseError> {
    let (first, mut input) = input.take_path_head()?;
    if position != SelectionPosition::Expression && input.at_punctuation(PunctuationKind::Dot) {
        input = input.take_punctuation(PunctuationKind::Dot, ".")?;
        let (member, rest) = input.take_identifier()?;
        return Ok(Some((
            StaticMachineArgument {
                evidence_projection: Some(syntax_trees::expression::EvidenceProjection {
                    term: first,
                    member,
                }),
                ..Default::default()
            },
            rest,
        )));
    }
    let path: std::sync::Arc<[Identifier]> = if member_count == 1 {
        std::sync::Arc::from([first])
    } else {
        let mut members = Vec::with_capacity(member_count);
        members.push(first);
        for _ in 1..member_count {
            let (member, rest) = input.take_path_separator()?.take_identifier()?;
            members.push(member);
            input = rest;
        }
        std::sync::Arc::from(members)
    };
    let arguments_start = match position {
        SelectionPosition::Expression | SelectionPosition::Argument
            if input.at_expression_arguments() =>
        {
            Some(input.take_punctuation(PunctuationKind::ColonColon, "::")?)
        }
        SelectionPosition::Expression => None,
        SelectionPosition::Type | SelectionPosition::Argument => Some(input),
    };
    let application = if let Some(arguments_start) = arguments_start
        && let Some((mut application, rest)) =
            try_parse_static_symbol_application(syntax_trees, arguments_start)?
    {
        input = rest;
        if input.at_path_member() {
            let member_start = input.take_punctuation(PunctuationKind::ColonColon, "::")?;
            let Some((member, rest)) =
                parse_name_selection(syntax_trees, member_start.deepen()?, position)?
            else {
                return Ok(None);
            };
            std::sync::Arc::make_mut(&mut application).member =
                syntax_trees.expressions.insert_static_member(member);
            input = rest.with_depth(member_start.depth());
        }
        Some(application)
    } else {
        None
    };
    Ok(Some((
        StaticMachineArgument {
            path,
            application,
            ..Default::default()
        },
        input,
    )))
}

// Parsing a value as a selection first would parse the nested arguments
// twice at every level. Look through the members before building a path.
fn application_starts_value(after: Input<'_, '_>) -> bool {
    if after.at_punctuation(PunctuationKind::LeftParen) {
        return true;
    }
    match applied_requirement_member(after) {
        Some(RequirementHead::Called { .. }) => true,
        Some(RequirementHead::Uninvoked { rest }) => rest
            .first_punctuation()
            .is_some_and(is_arithmetic_infix_punctuation),
        None => false,
    }
}

fn after_argument_selection_chain<'tokens, 'source>(
    mut rest: Input<'tokens, 'source>,
) -> Option<Input<'tokens, 'source>> {
    loop {
        if rest.at_punctuation(PunctuationKind::Dot) {
            let after_dot = rest.after_raw_prefix(1);
            if after_dot
                .first_compact_kind()
                .is_some_and(|kind| kind.is_identifier_for_parser())
            {
                return Some(after_dot.after_raw_prefix(1));
            }
            return None;
        }
        let arguments_start = if rest.at_expression_arguments() {
            rest.after_raw_prefix(1)
        } else if rest.at_punctuation(PunctuationKind::Less) {
            rest
        } else {
            return Some(rest);
        };
        let after_arguments = arguments_start.after_static_argument_list()?;
        if !after_arguments.at_path_member() {
            return Some(after_arguments);
        }
        let (_, after_member) = after_arguments.after_raw_prefix(1).after_static_path()?;
        rest = after_member;
    }
}

fn try_parse_static_argument<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> Result<Option<(StaticMachineArgument, Input<'tokens, 'source>)>, ParseError> {
    if input.at_integer() {
        // A standalone literal lives in the argument itself. Only a larger
        // expression needs syntax rows and a rollback checkpoint.
        let rest = input.after_raw_prefix(1);
        if !matches!(
            rest.first_punctuation(),
            Some(PunctuationKind::Comma | PunctuationKind::Greater)
        ) {
            return Ok(try_parse_static_value_argument(syntax_trees, input));
        }
        let Ok(literal) = input.current_integer("integer literal") else {
            return Ok(None);
        };
        return Ok(Some((
            StaticMachineArgument {
                const_literal: Some(literal),
                ..Default::default()
            },
            rest,
        )));
    }
    // Keywords are also accepted in paths. A Boolean argument must retain
    // its value, just like the same literal inside parentheses.
    if input.at_boolean_literal() {
        return Ok(try_parse_static_value_argument(syntax_trees, input));
    }
    if input.at_punctuation(PunctuationKind::At) {
        return parse_static_type_argument(syntax_trees, input).map(Some);
    }
    if input.at_punctuation(PunctuationKind::LeftBracket) {
        let argument_checkpoint = syntax_trees.append_checkpoint();
        let parsed = parse_static_type_argument(syntax_trees, input);
        if let Err(error) = &parsed
            && error.kind == crate::ParseRefusalKind::RetiredSyntax
        {
            syntax_trees.rewind_appended(argument_checkpoint);
            return parsed.map(Some);
        }
        if let Ok((argument, rest)) = parsed
            && (rest.at_punctuation(PunctuationKind::Comma)
                || rest.at_punctuation(PunctuationKind::Greater))
        {
            return Ok(Some((argument, rest)));
        }
        syntax_trees.rewind_appended(argument_checkpoint);
        return Ok(try_parse_static_value_argument(syntax_trees, input));
    }
    let Some((member_count, rest)) = input.after_static_path() else {
        return Ok(try_parse_static_value_argument(syntax_trees, input));
    };
    // Only an application or a projection can extend the path as a
    // static name. Leave type and value paths to their own parsers.
    let first_punct = rest.first_punctuation();
    if matches!(
        first_punct,
        Some(PunctuationKind::Comma | PunctuationKind::Greater)
    ) {
        if member_count == 1 && input.at_contextual("bool") {
            return parse_static_type_argument(syntax_trees, input).map(Some);
        }
        return parse_measured_selection(
            syntax_trees,
            input,
            SelectionPosition::Argument,
            member_count,
        );
    } else if matches!(first_punct, Some(PunctuationKind::ColonColon)) {
        if rest
            .after_expression_arguments()
            .is_some_and(application_starts_value)
        {
            return Ok(try_parse_static_value_argument(syntax_trees, input));
        }
    } else if matches!(
        first_punct,
        Some(PunctuationKind::Less | PunctuationKind::Dot)
    ) {
        // Inspect the token after the balanced selection chain before parsing so
        // constrained types (`T<U>::M in D`) and arithmetic tails do not rewind.
    } else if rest.at_punctuation(PunctuationKind::LeftBracket) || rest.at_contextual("in") {
        return parse_static_type_argument(syntax_trees, input).map(Some);
    } else {
        return Ok(try_parse_static_value_argument(syntax_trees, input));
    }
    if let Some(after_selection) = after_argument_selection_chain(rest) {
        if after_selection.at_punctuation(PunctuationKind::LeftBracket)
            || after_selection.at_contextual("in")
        {
            return parse_static_type_argument(syntax_trees, input).map(Some);
        }
        if !(after_selection.at_punctuation(PunctuationKind::Comma)
            || after_selection.at_punctuation(PunctuationKind::Greater))
        {
            return Ok(try_parse_static_value_argument(syntax_trees, input));
        }
    } else {
        return Ok(try_parse_static_value_argument(syntax_trees, input));
    }
    let argument_checkpoint = syntax_trees.append_checkpoint();
    let Some((argument, rest)) = parse_measured_selection(
        syntax_trees,
        input,
        SelectionPosition::Argument,
        member_count,
    )?
    else {
        syntax_trees.rewind_appended(argument_checkpoint);
        return Ok(try_parse_static_value_argument(syntax_trees, input));
    };
    if rest.at_punctuation(PunctuationKind::LeftBracket) || rest.at_contextual("in") {
        syntax_trees.rewind_appended(argument_checkpoint);
        return parse_static_type_argument(syntax_trees, input).map(Some);
    }

    if !(rest.at_punctuation(PunctuationKind::Comma)
        || rest.at_punctuation(PunctuationKind::Greater))
    {
        syntax_trees.rewind_appended(argument_checkpoint);
        return Ok(try_parse_static_value_argument(syntax_trees, input));
    }

    Ok(Some((argument, rest)))
}

fn try_parse_static_value_argument<'tokens, 'source>(
    syntax: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> Option<(StaticMachineArgument, Input<'tokens, 'source>)> {
    let checkpoint = syntax.append_checkpoint();
    let Some((expression, rest)) =
        crate::expressions::static_arguments::parse_static_argument_expression(syntax, input)
    else {
        syntax.rewind_appended(checkpoint);
        return None;
    };
    let argument = match syntax.expressions.expression(expression) {
        // Bare names belong to `parse_name_selection`; standalone integers are
        // extracted inline and rewound so they don't leave dead expression rows.
        ExpressionNode::Name { .. } => {
            syntax.rewind_appended(checkpoint);
            return None;
        }
        ExpressionNode::Integer(literal) => {
            let literal = literal.clone();
            syntax.rewind_appended(checkpoint);
            StaticMachineArgument {
                const_literal: Some(literal),
                ..Default::default()
            }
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
        | ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::Indexed(_)
        | ExpressionNode::Membership(_)
        | ExpressionNode::Member(_)
        | ExpressionNode::Borrow(_)
        | ExpressionNode::Range(_)
        | ExpressionNode::RequirementBinding(_)
        | ExpressionNode::StructLiteral(_)
        | ExpressionNode::String(_)
        | ExpressionNode::Unary(_)
        | ExpressionNode::TypeExpression(_)
        | ExpressionNode::ZeroValue(_) => StaticMachineArgument {
            type_reference: syntax.type_references.insert(
                syntax_trees::types::TypeReferenceNode::ConstExpression(expression),
            ),
            ..Default::default()
        },
    };
    Some((argument, rest))
}

pub(crate) fn try_parse_static_symbol_application<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> Result<
    Option<(
        std::sync::Arc<StaticSymbolApplication>,
        Input<'tokens, 'source>,
    )>,
    ParseError,
> {
    // Trying each argument as both a name and a value would double the
    // work per nesting level if we descended into an unclosed list.
    if input.after_static_argument_list().is_none() {
        return Ok(None);
    }
    let checkpoint = syntax_trees.append_checkpoint();
    let result = parse_static_argument_list(syntax_trees, input);
    if !matches!(&result, Ok(Some(_))) {
        syntax_trees.rewind_appended(checkpoint);
    }
    Ok(result?.map(|(items, rest)| {
        let application = StaticSymbolApplication {
            member: arena::Handle::invalid(),
            lifetime_arguments: items.lifetimes,
            arguments: items.arguments,
        };
        (std::sync::Arc::new(application), rest)
    }))
}

// Both callers have located the closing angle. Only a symbol selection
// needs a member slot and a boxed application around these two slices.
fn parse_static_argument_list<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> Result<Option<(StaticCallArguments, Input<'tokens, 'source>)>, ParseError> {
    let mut cursor = input.take_punctuation(PunctuationKind::Less, "<")?;
    let mut items = StaticCallArguments::default();
    let mut preceding_lifetimes = Vec::new();
    while cursor.at_punctuation(PunctuationKind::Apostrophe) {
        cursor = cursor.take_punctuation(PunctuationKind::Apostrophe, "'")?;
        let (lifetime, rest) = cursor.take_identifier()?;
        let after_comma = rest.take_comma()?;
        cursor = after_comma.unwrap_or(rest);
        if after_comma.is_some() && cursor.at_punctuation(PunctuationKind::Apostrophe) {
            preceding_lifetimes.push(lifetime);
            continue;
        }
        items.lifetimes = finish_static_arguments(preceding_lifetimes, lifetime);
        if cursor.at_punctuation(PunctuationKind::Greater) {
            return Ok(Some((
                items,
                cursor.take_punctuation(PunctuationKind::Greater, ">")?,
            )));
        }
        if after_comma.is_none() {
            return Ok(None);
        }
        break;
    }

    let mut preceding_arguments = Vec::new();
    loop {
        if cursor.at_punctuation(PunctuationKind::Apostrophe) {
            return Err(cursor.error_here(
                "lifetime arguments precede type, const, and static-machine arguments",
            ));
        }
        let Some((argument, rest)) = try_parse_static_argument(syntax_trees, cursor)? else {
            return Ok(None);
        };
        let after_comma = rest.take_comma()?;
        cursor = after_comma.unwrap_or(rest);
        if cursor.at_punctuation(PunctuationKind::Greater) {
            items.arguments = finish_static_arguments(preceding_arguments, argument);
            return Ok(Some((
                items,
                cursor.take_punctuation(PunctuationKind::Greater, ">")?,
            )));
        }
        if after_comma.is_none() {
            return Ok(None);
        }
        preceding_arguments.push(argument);
    }
}

// A trailing comma does not require scratch space for a single item.
fn finish_static_arguments<Argument>(
    mut preceding: Vec<Argument>,
    last: Argument,
) -> std::sync::Arc<[Argument]> {
    if preceding.is_empty() {
        std::sync::Arc::from([last])
    } else {
        preceding.push(last);
        std::sync::Arc::from(preceding)
    }
}

fn parse_static_type_argument<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> Result<(StaticMachineArgument, Input<'tokens, 'source>), ParseError> {
    let (type_reference, rest) =
        crate::types::references::parse_type_reference_handle(syntax_trees, input)?;
    Ok((
        StaticMachineArgument {
            type_reference,
            ..Default::default()
        },
        rest,
    ))
}

// `owner.tests.group::<Requirement>()` registers a test group through the
// Build's `tests` facet (wiki/spec/build/testing.md). The facet is a value
// operand, so its receiver takes the same member projection an ordinary
// `owner.tests` value does rather than the static path a dotted call
// prefix otherwise becomes. Every other call keeps its parsed receiver.
fn spell_test_group_facet(
    syntax_trees: &mut SyntaxTrees,
    target: &Identifier,
    members: HandleSpan<Identifier>,
) -> Option<ExpressionHandle> {
    if target.as_str(syntax_trees) != "group" {
        return None;
    }
    let (facet, owner_path) = split_call_path(syntax_trees, members)?;
    if owner_path.is_empty() || facet.as_str(syntax_trees) != "tests" {
        return None;
    }
    let facet_span = facet.source_span();
    let facet = facet.clone();
    let owner = syntax_trees.expressions.insert(ExpressionNode::Name {
        members: owner_path,
        application: None,
    });
    let receiver = syntax_trees.expressions.insert_member_expression(
        TableMemberExpression {
            receiver: owner,
            access_source_span: facet_span,
            qualifier: None,
            member: facet,
            position: None,
            case_variant: None,
        },
        facet_span,
    );
    Some(receiver)
}

/// The callee keeps the full name. The receiver and test facet owner
/// are prefixes in the same syntax page, with no extra identifier rows.
fn split_call_path(
    syntax_trees: &SyntaxTrees,
    path: HandleSpan<Identifier>,
) -> Option<(&Identifier, HandleSpan<Identifier>)> {
    let target = syntax_trees
        .expressions
        .identifier_path_members(path)
        .last()?;
    let receiver = HandleSpan::from_parts_or_empty(path.start(), path.count() - 1);
    Some((target, receiver))
}

fn call_path_target_and_receiver(
    syntax_trees: &mut SyntaxTrees,
    path: HandleSpan<Identifier>,
    has_machine_arguments: bool,
) -> Option<(Identifier, ExpressionHandle, bool)> {
    let (target, members) = split_call_path(syntax_trees, path)?;
    let target = target.clone();
    // Decide the projection before publishing a static receiver that it would replace.
    if has_machine_arguments
        && let Some(projection) = spell_test_group_facet(syntax_trees, &target, members)
    {
        return Some((target, projection, false));
    }
    let receiver = if members.is_empty() {
        ExpressionHandle::invalid()
    } else {
        syntax_trees.expressions.insert(ExpressionNode::Name {
            members,
            application: None,
        })
    };
    Some((target, receiver, true))
}

#[cfg(test)]
mod transaction_tests;
