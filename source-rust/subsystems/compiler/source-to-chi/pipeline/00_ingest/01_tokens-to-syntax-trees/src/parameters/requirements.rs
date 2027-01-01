// Parses structural machine parameter contracts, rejects retired `requires machine`
// clauses, and checks that no untyped machine parameter remains without a contract.

use crate::contracts::signatures::parse_signature_clauses;
use crate::parameters::callable::{parse_optional_parameters, parse_optional_return_type};
use crate::parameters::generics::GenericParameterSyntax;
use crate::parameters::generics::parse_generic_parameters;
use crate::token_input::cursor::{Input, ParseResult};
use arena::HandleSpan;
use syntax_trees::SyntaxTrees;
use tokens::{KeywordKind, PunctuationKind};

pub(crate) fn parse_machine_parameter_contracts<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    _type_parameters: HandleSpan<syntax_trees::item::TypeParameter>,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, ()> {
    if !input.at_contextual("requires") {
        return Ok(((), input));
    }
    let requires_span = input.current_source_span();
    let after_keyword = input.take_contextual("requires")?;
    if !after_keyword.at_keyword(KeywordKind::Machine) {
        return Ok(((), input));
    }
    let after_machine = after_keyword.take_keyword(KeywordKind::Machine, "machine")?;
    let (name, after_name) = after_machine.take_identifier()?;
    let rendered = name.as_str(syntax_trees);

    if after_name.at_punctuation(PunctuationKind::ColonColon) {
        return Err(after_name.error_here(
            "one-off `requires machine T::member(...)` requirements are unsupported; declare a trait and bind an explicit conformance",
        ));
    }

    if after_name.at_contextual("satisfies") {
        return Err(crate::errors::parse_error::ParseError::with_kind(
            diagnostics::ParseRefusalKind::RetiredSyntax,
            format!(
                "`requires machine {rendered} satisfies ...` has been removed; declare it in the parameter list as `const {rendered}: Trait::requirement`"
            ),
            requires_span,
        ));
    }

    Err(crate::errors::parse_error::ParseError::with_kind(
        diagnostics::ParseRefusalKind::RetiredSyntax,
        format!(
            "`requires machine {rendered}(...)` was removed; declare `data Callback = machine(...);` and use `const {rendered}: Callback`"
        ),
        requires_span,
    ))
}

pub(crate) fn parse_structural_machine_contract<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    name: syntax_trees::identifier::Identifier,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, syntax_trees::item::StateSignature> {
    let (nested_generic_parameters, after_type_parameters) = parse_generic_parameters(
        syntax_trees,
        input,
        GenericParameterSyntax::CallableSignature,
    )?;
    let nested_type_parameters = nested_generic_parameters.type_parameters;
    let (parameters, after_parameters) =
        parse_optional_parameters(syntax_trees, after_type_parameters)?;
    let (return_type, after_return) = parse_optional_return_type(syntax_trees, after_parameters)?;
    let ((), after_nested_contracts) =
        parse_machine_parameter_contracts(syntax_trees, nested_type_parameters, after_return)?;
    let (clauses, rest) =
        parse_signature_clauses(syntax_trees, after_nested_contracts, nested_type_parameters)?;
    validate_machine_parameter_contracts(syntax_trees, nested_type_parameters, rest)?;
    if clauses.admitted_same_stack_bytes != 0 {
        return Err(
            rest.error_here("`stack N bytes` requires a bodyless foreign boundary requirement")
        );
    }
    if clauses.service_reach_is_installation_bound {
        return Err(rest.error_here(
                "`reaches <= Bound` is installation-selected and cannot appear on a structural machine parameter",
            ));
    }
    if let Some(span) =
        crate::contracts::effects::callback_delegation_span(syntax_trees, clauses.contracts)
    {
        return Err(crate::errors::parse_error::ParseError::with_kind(
            diagnostics::ParseRefusalKind::InvalidClause,
            "`from <Callback>` operational delegation is permitted only on a bodyless `boundary machine` or `boundary trait` requirement",
            span,
        ));
    }
    let contract = syntax_trees::item::StateSignature {
        name,
        lifetime_parameters: nested_generic_parameters.lifetime_parameters,
        type_parameters: nested_type_parameters,
        parameters,
        native_callback_parameters: Vec::new(),
        return_type,
        service_reach_keyword_source_spans: clauses.service_reach_keyword_source_spans,
        service_reaches: clauses.service_reaches,
        invokes: clauses.invokes,
        suspends_keyword_source_spans: clauses.suspends_keyword_source_spans,
        blocks_keyword_source_spans: clauses.blocks_keyword_source_spans,
        suspends: clauses.suspends,
        blocks: clauses.blocks,
        suspend_modality: clauses.suspend_modality,
        block_modality: clauses.block_modality,
        admitted_same_stack_bytes: 0,
        contracts: clauses.contracts,
        terminates_guarantee: clauses.terminates_guarantee,
        contract_axes: clauses.contract_axes,
        ..crate::parameters::callable::blank_state_signature()
    };
    Ok((contract, rest))
}

pub(crate) fn validate_machine_parameter_contracts(
    syntax_trees: &SyntaxTrees,
    type_parameters: HandleSpan<syntax_trees::item::TypeParameter>,
    input: Input<'_, '_>,
) -> Result<(), crate::errors::parse_error::ParseError> {
    if type_parameters.is_empty() {
        return Ok(());
    }
    if let Some(missing) = syntax_trees
        .items
        .type_parameters(type_parameters)
        .iter()
        .find(|parameter| {
            matches!(
                parameter.kind,
                syntax_trees::item::TypeParameterKind::Machine { contract: None }
            )
        })
    {
        return Err(input.error_here(format!(
            "machine parameter `{}` requires a declared contract; use a typed static parameter such as `const {}: Callback`",
            missing.name.as_str(syntax_trees),
            missing.name.as_str(syntax_trees),
        )));
    }

    Ok(())
}
