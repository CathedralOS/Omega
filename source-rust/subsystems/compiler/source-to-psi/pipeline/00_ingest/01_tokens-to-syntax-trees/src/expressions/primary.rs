// Primary-operand probes and lookahead helpers for uninvoked static
// applications, applied requirement calls, generic type operands, and type-start prefixes.

use crate::expressions::postfix::{
    SelectionPosition, StaticCallArguments, parse_name_selection,
    try_parse_static_machine_arguments,
};
use crate::token_input::cursor::Input;
use crate::types::references::parse_type_reference_handle;
use source_text::SourceSpan;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{ExpressionHandle, ExpressionNode, StaticMachineArgument};
use syntax_trees::identifier::Identifier;
use syntax_trees::types::TypeReferenceHandle;
use tokens::PunctuationKind;

pub(crate) fn try_uninvoked_application<'tokens, 'source>(
    syntax: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    followed_by: Option<PunctuationKind>,
) -> Option<(StaticMachineArgument, Input<'tokens, 'source>)> {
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

pub(crate) enum RequirementHead<'tokens, 'source> {
    Called { separator: Input<'tokens, 'source> },
    Uninvoked { rest: Input<'tokens, 'source> },
}

/// Stop before the called member or at the end of the selection. The
/// static argument parser needs the latter cursor to recognize arithmetic.
pub(crate) fn applied_requirement_member<'tokens, 'source>(
    mut separator: Input<'tokens, 'source>,
) -> Option<RequirementHead<'tokens, 'source>> {
    while separator.at_path_member() {
        let (_, rest) = separator
            .take_path_separator()
            .ok()?
            .take_identifier()
            .ok()?;
        let after = if rest.at_expression_arguments() {
            rest.take_path_separator()
                .ok()?
                .after_static_argument_list()?
        } else {
            rest
        };
        if after.at_punctuation(PunctuationKind::LeftParen) {
            return Some(RequirementHead::Called { separator });
        }
        separator = after;
    }
    Some(RequirementHead::Uninvoked { rest: separator })
}

pub(crate) struct AppliedRequirementHead {
    pub receiver: ExpressionHandle, // `TypeExpression` wrapping either the generic trait or a chained `StaticSelection`.
    pub target: Identifier,         // The invoked member name immediately after `member_separator`.
    pub machine_arguments: StaticCallArguments,
}

#[inline(never)]
pub(crate) fn try_applied_requirement_head<'tokens, 'source>(
    syntax: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    member_separator: Input<'tokens, 'source>,
) -> Option<(AppliedRequirementHead, Input<'tokens, 'source>)> {
    let checkpoint = syntax.append_checkpoint();
    let accepted = (|| {
        // Validate the first application as a generic type. A longer receiver
        // retains the entire selection instead of the provisional generic.
        let receiver_checkpoint = syntax.append_checkpoint();
        let (name, rest) = crate::types::references::parse_static_name(input).ok()?;
        let arguments_start = rest.take_path_separator().ok()?;
        let (reference, after_head) = crate::types::references::parse_named_type_reference(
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
        let reference = if member_separator.len() == after_head.len() {
            reference
        } else {
            let receiver = input.slice_before(member_separator);
            syntax.rewind_appended(receiver_checkpoint);
            let (selection, after_receiver) =
                parse_name_selection(syntax, receiver, SelectionPosition::Expression).ok()??;
            if !after_receiver.is_empty() {
                return None;
            }
            syntax
                .type_references
                .insert(syntax_trees::types::TypeReferenceNode::StaticSelection(
                    Box::new(selection),
                ))
        };
        let receiver = spanned(
            syntax,
            ExpressionNode::TypeExpression(reference),
            input.source_span_until(member_separator),
        );
        let (target, rest) = member_separator
            .take_path_separator()
            .ok()?
            .take_identifier()
            .ok()?;
        let (machine_arguments, rest) = if rest.at_expression_arguments() {
            try_parse_static_machine_arguments(syntax, rest).ok()??
        } else {
            (StaticCallArguments::default(), rest)
        };
        Some((
            AppliedRequirementHead {
                receiver,
                target,
                machine_arguments,
            },
            rest,
        ))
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
                .any(|domain| !domain.arguments.is_empty()),
            syntax_trees::types::TypeReferenceNode::Reference { .. }
            | syntax_trees::types::TypeReferenceNode::FixedArray { .. }
            | syntax_trees::types::TypeReferenceNode::Slice { .. }
            | syntax_trees::types::TypeReferenceNode::StaticSelection(_)
            | syntax_trees::types::TypeReferenceNode::ConstructorCarrier(_)
            | syntax_trees::types::TypeReferenceNode::Callable { .. }
            | syntax_trees::types::TypeReferenceNode::ConstExpression(_)
            | syntax_trees::types::TypeReferenceNode::Named(_)
            | syntax_trees::types::TypeReferenceNode::SomeOpening(_)
            | syntax_trees::types::TypeReferenceNode::Unit => false,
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
