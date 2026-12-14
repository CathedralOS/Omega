use crate::expressions::postfix::{SelectionPosition, parse_name_selection};
use crate::token_input::cursor::Input;
use crate::types::references::parse_type_reference_handle;
use source_text::SourceSpan;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{ExpressionHandle, ExpressionNode, StaticMachineArgument};
use syntax_trees::types::TypeReferenceHandle;
use tokens::PunctuationKind;

pub(crate) fn try_uninvoked_application<'tokens, 'source>(
    syntax: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    followed_by: Option<PunctuationKind>,
) -> Option<(StaticMachineArgument, Input<'tokens, 'source>)> {
    if !input.at_path_head() {
        return None;
    }
    // Plain paths and direct calls belong to the primary and postfix
    // parsers. Avoid building and discarding a selection for either one.
    let (_, mut after_name) = input.take_path_head().ok()?;
    while after_name.at_path_member() {
        (_, after_name) = after_name
            .take_path_separator()
            .ok()?
            .take_identifier()
            .ok()?;
    }
    if !after_name.at_expression_arguments() {
        return None;
    }
    let after_arguments = after_name
        .take_punctuation(PunctuationKind::ColonColon, "::")
        .ok()?
        .after_static_argument_list()?;
    if after_arguments.at_punctuation(PunctuationKind::LeftParen) {
        return None;
    }
    let checkpoint = syntax.append_checkpoint();
    let accepted = (|| {
        let (selection, rest) =
            parse_name_selection(syntax, input, SelectionPosition::Expression).ok()??;
        if selection.application.is_none()
            || rest.at_punctuation(PunctuationKind::LeftParen)
            || followed_by.is_some_and(|token| !rest.at_punctuation(token))
        {
            return None;
        }
        Some((selection, rest))
    })();
    if accepted.is_none() {
        syntax.rewind_appended(checkpoint);
    }
    accepted
}

pub(crate) fn spanned(
    syntax_trees: &mut SyntaxTrees,
    node: ExpressionNode,
    source_span: SourceSpan,
) -> ExpressionHandle {
    let expression = syntax_trees.expressions.insert(node);
    syntax_trees
        .expressions
        .set_source_span(expression, source_span);
    expression
}

pub(crate) fn try_applied_requirement_head<'tokens, 'source>(
    syntax: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> Option<(TypeReferenceHandle, Input<'tokens, 'source>)> {
    if !input.at_path_head() {
        return None;
    }
    let (_, after_name) = input.take_path_head().ok()?;
    if !after_name.at_path_member() && !after_name.at_expression_arguments() {
        return None;
    }
    probe_applied_requirement_head(syntax, input)
}

#[inline(never)]
fn probe_applied_requirement_head<'tokens, 'source>(
    syntax: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> Option<(TypeReferenceHandle, Input<'tokens, 'source>)> {
    let checkpoint = syntax.append_checkpoint();
    let accepted = (|| {
        // This expression owns the applied receiver head; the call parser
        // consumes its member. A full type can itself include that member.
        let receiver_checkpoint = syntax.append_checkpoint();
        let (name, rest) = crate::types::references::parse_static_name(input).ok()?;
        if !rest.at_expression_arguments() {
            return None;
        }
        let arguments_start = rest
            .take_punctuation(PunctuationKind::ColonColon, "::")
            .ok()?;
        // An applied head is followed by `::member`. Find the list's end
        // before parsing it, so a list that is not a head is not read twice.
        let after_arguments = arguments_start.after_static_argument_list()?;
        if !after_arguments.at_punctuation(PunctuationKind::ColonColon)
            || after_arguments.at_expression_arguments()
        {
            return None;
        }
        let (reference, rest) = crate::types::references::parse_named_type_reference(
            syntax,
            name,
            arguments_start,
            crate::types::references::TypePosition::WithoutDomainSuffix,
        )
        .ok()?;
        if !matches!(
            syntax.type_references.type_reference(reference),
            syntax_trees::types::TypeReferenceNode::Generic { .. }
        ) {
            return None;
        }
        let after_head = rest;
        let mut member_separator = rest;
        loop {
            if !member_separator.at_punctuation(PunctuationKind::ColonColon) {
                return None;
            }
            let member_start = member_separator
                .take_punctuation(PunctuationKind::ColonColon, "::")
                .ok()?;
            let (_, after_member) = member_start.take_identifier().ok()?;
            let is_call = if after_member.at_expression_arguments() {
                let argument_checkpoint = syntax.append_checkpoint();
                let parsed_static_arguments =
                    crate::expressions::postfix::try_parse_static_machine_arguments(
                        syntax,
                        after_member,
                    );
                syntax.rewind_appended(argument_checkpoint);
                parsed_static_arguments.ok()?.is_some()
            } else {
                after_member.at_punctuation(PunctuationKind::LeftParen)
            };
            if is_call {
                if member_separator.len() == after_head.len() {
                    return Some((reference, member_separator));
                }
                let receiver = input.slice_before(member_separator);
                syntax.rewind_appended(receiver_checkpoint);
                let (selection, after_receiver) =
                    parse_name_selection(syntax, receiver, SelectionPosition::Expression)
                        .ok()??;
                if !after_receiver.is_empty() {
                    return None;
                }
                let reference = syntax.type_references.insert(
                    syntax_trees::types::TypeReferenceNode::StaticSelection(Box::new(selection)),
                );
                return Some((reference, member_separator));
            }
            member_separator = if after_member.at_expression_arguments() {
                let static_arguments_start = after_member
                    .take_punctuation(PunctuationKind::ColonColon, "::")
                    .ok()?;
                crate::expressions::postfix::try_parse_static_symbol_application(
                    syntax,
                    static_arguments_start,
                )
                .ok()??
                .1
            } else {
                after_member
            };
        }
    })();
    if accepted.is_none() {
        syntax.rewind_appended(checkpoint);
    }
    accepted
}

pub(crate) fn try_generic_type_operand<'tokens, 'source>(
    syntax: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    allow_body_delimiter: bool,
    is_equality_operand: impl FnOnce(Input<'tokens, 'source>) -> bool,
) -> Option<(TypeReferenceHandle, Input<'tokens, 'source>)> {
    let checkpoint = syntax.append_checkpoint();
    let accepted = (|| {
        let (reference, rest) = parse_type_reference_handle(syntax, input).ok()?;
        let is_applied_type = match syntax.type_references.type_reference(reference) {
            syntax_trees::types::TypeReferenceNode::Generic { .. } => true,
            syntax_trees::types::TypeReferenceNode::Constrained { constraints, .. } => syntax
                .type_references
                .constraints(*constraints)
                .iter()
                .any(|constraint| {
                    matches!(
                        constraint,
                        syntax_trees::types::TypeConstraintNode::Domain(domain)
                            if !domain.arguments.is_empty()
                    )
                }),
            _ => false,
        };
        (is_applied_type
            && accepts_generic_type_operand_delimiter(rest, allow_body_delimiter)
            && is_equality_operand(rest))
        .then_some((reference, rest))
    })();
    if accepted.is_none() {
        syntax.rewind_appended(checkpoint);
    }
    accepted
}

fn accepts_generic_type_operand_delimiter(rest: Input<'_, '_>, allow_body_delimiter: bool) -> bool {
    match rest.first_punctuation() {
        Some(PunctuationKind::LeftBrace) => allow_body_delimiter,
        Some(punctuation) => matches!(
            punctuation,
            PunctuationKind::Arrow
                | PunctuationKind::EqualEqual
                | PunctuationKind::ExclamationEqual
                | PunctuationKind::PipePipe
                | PunctuationKind::AndAnd
                | PunctuationKind::Comma
                | PunctuationKind::Semicolon
                | PunctuationKind::RightBrace
                | PunctuationKind::RightParen
        ),
        None => {
            rest.is_empty()
                || matches!(
                    rest.current_word_spelling(),
                    Some(
                        "requires"
                            | "ensures"
                            | "terminates"
                            | "decreases"
                            | "reaches"
                            | "effects"
                            | "invokes"
                            | "suspends"
                            | "blocks"
                            | "crashes"
                            | "boundary"
                            | "satisfies"
                    )
                )
        }
    }
}

pub(crate) fn starts_fixed_array_type(input: Input<'_, '_>) -> bool {
    crate::token_input::delimiters::starts_fixed_array_type(input.compact_kinds())
}

pub(crate) fn starts_lifetime_reference_type(input: Input<'_, '_>) -> bool {
    input.at_punctuation(PunctuationKind::At)
        && input
            .after_raw_prefix(1)
            .at_punctuation(PunctuationKind::Apostrophe)
}
