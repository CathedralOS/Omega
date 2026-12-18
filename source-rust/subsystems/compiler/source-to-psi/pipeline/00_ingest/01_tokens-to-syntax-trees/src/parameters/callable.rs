// Parses callable parameter lists, optional return types, and baseline
// `StateSignature` records.

use crate::errors::parse_error::ParseError;
use crate::parameters::relevance::parse_binding_relevance_brackets;
use crate::token_input::cursor::{Input, ParseResult};
use crate::types::references::{
    parse_binding_type_reference, parse_type_reference_handle_allowing_borrow,
};
use arena::{Handle, HandleSpan};
use syntax_trees::SyntaxTrees;
use syntax_trees::item::{StateParameterHandle, StateSignature};
use syntax_trees::types::TypeReferenceHandle;
use tokens::{KeywordKind, PunctuationKind};

pub(crate) fn parse_optional_parameters<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, HandleSpan<StateParameterHandle>> {
    if !input.at_punctuation(PunctuationKind::LeftParen) {
        return Ok((HandleSpan::empty(), input));
    }

    let mut input = input.take_punctuation(PunctuationKind::LeftParen, "(")?;
    let mut parameters = arena::HandleSpan::empty();

    if !input.at_punctuation(PunctuationKind::RightParen) {
        loop {
            let (parameter, rest) = parse_parameter(syntax_trees, input)?;
            let handle = syntax_trees.items.append_state_parameter_handle(parameter);
            parameters.push_contiguous(handle);
            input = rest;
            let Some(next) = input.take_comma()? else {
                break;
            };
            input = next;
        }
    }

    let input = input.take_punctuation(PunctuationKind::RightParen, ")")?;
    let parameters = parameters;
    Ok((parameters, input))
}

pub(crate) fn parse_optional_return_type<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, TypeReferenceHandle> {
    if !input.at_punctuation(PunctuationKind::Arrow) {
        return Ok((TypeReferenceHandle::invalid(), input));
    }

    let input = input.take_punctuation(PunctuationKind::Arrow, "->")?;
    parse_type_reference_handle_allowing_borrow(syntax_trees, input)
}

pub(crate) fn parse_parameter<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, StateParameterHandle> {
    let (is_const, input) = if input.at_contextual("const") {
        (true, input.take_contextual("const")?)
    } else {
        (false, input)
    };
    let original = input;
    let (leading_mutable, input) = input.take_binding_mutability()?;

    let (receiver_access, input) = if input.at_punctuation(PunctuationKind::At) {
        let input = input.take_punctuation(PunctuationKind::At, "@")?;
        let (access, input) = input.take_reference_access();
        (Some(access), input)
    } else {
        (None, input)
    };

    if input.at_keyword(KeywordKind::SelfValue) {
        return Err(input.error_here(
            "`self` receivers are retired; declare an explicit named parameter and type",
        ));
    }

    if leading_mutable {
        return Err(original.error_here(
            "a parameter is an immutable input; declare a writable local with `mutable name: T`",
        ));
    }
    let (name, input) = input.take_identifier()?;
    let (relevance, input) = parse_binding_relevance_brackets(input, "parameter")?;
    let input = input.take_punctuation(PunctuationKind::Colon, ":")?;
    let (type_reference, borrowed_mutable, input) =
        parse_parameter_type_reference(syntax_trees, input)?;
    Ok((
        syntax_trees
            .items
            .insert_state_parameter_node(syntax_trees::item::StateParameterNode {
                name,
                type_reference,
                is_const,
                is_mutable: receiver_access.is_some_and(|access| access.is_exclusive())
                    || borrowed_mutable,
                relevance,
            }),
        input,
    ))
}

// Only a leading `@mutable` / `@write_only` reference type marks the parameter
// as mutably borrowed; bare `mutable` parameter modifiers are rejected earlier.
fn parse_parameter_type_reference<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> Result<(TypeReferenceHandle, bool, Input<'tokens, 'source>), ParseError> {
    let starts_with_at = input.at_punctuation(PunctuationKind::At);
    let (type_reference, input) = parse_binding_type_reference(syntax_trees, input)?;
    let borrowed_mutable = starts_with_at
        && matches!(
            syntax_trees.type_references.type_reference(type_reference),
            syntax_trees::types::TypeReferenceNode::Reference {
                access: language_core::ReferenceAccess::Mutable
                    | language_core::ReferenceAccess::WriteOnly,
                ..
            }
        );
    Ok((type_reference, borrowed_mutable, input))
}
pub(crate) fn parse_callable_signature<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, StateSignature> {
    let (name, input) = input.take_identifier()?;
    let (parameters, input) = parse_optional_parameters(syntax_trees, input)?;
    let (return_type, input) = parse_optional_return_type(syntax_trees, input)?;

    Ok((
        StateSignature {
            name,
            parameters,
            return_type,
            ..blank_state_signature()
        },
        input,
    ))
}

// Baseline signature before clauses narrow it: terminates by default with open
// reach and a closed empty crash ceiling.
pub(crate) fn blank_state_signature() -> syntax_trees::item::StateSignature {
    syntax_trees::item::StateSignature {
        name: syntax_trees::identifier::Identifier::generated("*"),
        spelling: None,
        lifetime_parameters: Vec::new(),
        type_parameters: HandleSpan::empty(),
        conformance_bounds: Vec::new(),
        parameters: HandleSpan::empty(),
        native_callback_parameters: Vec::new(),
        return_type: Handle::invalid(),
        service_reach_is_installation_bound: false,
        service_reach_keyword_source_spans: Vec::new(),
        service_reaches: HandleSpan::empty(),
        invokes: HandleSpan::empty(),
        suspends_keyword_source_spans: Vec::new(),
        blocks_keyword_source_spans: Vec::new(),
        suspends: false,
        blocks: false,
        suspend_modality: language_core::OperationalModality::Never,
        block_modality: language_core::OperationalModality::Never,
        admitted_same_stack_bytes: 0,
        contracts: HandleSpan::empty(),
        default_body: None,
        terminates_guarantee: true,
        contract_axes: language_core::CallableContractAxes::from_clauses(false, true, false)
            .expect("open reach with closed empty crash ceiling is valid"),
    }
}
