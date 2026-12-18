// Parses `capability` declarations, their fields, and their `state` contract blocks.

use crate::contracts::facts::parse_proof_facts_until;
use crate::declarations::namespaces::take_optional_semicolon;
use crate::parameters::callable::parse_callable_signature;
use crate::token_input::cursor::{Input, ParseResult};
use crate::types::references::parse_type_reference_handle;
use syntax_trees::SyntaxTrees;
use syntax_trees::item::{
    CapabilityContract, CapabilityContractKind, CapabilityDefinition, CapabilityField,
    CapabilityMember, CapabilityState,
};
use tokens::{KeywordKind, PunctuationKind};

pub(crate) fn parse_capability_definition<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, CapabilityDefinition> {
    let (name, mut input) = input.take_identifier()?;
    input = input.take_punctuation(PunctuationKind::LeftBrace, "{")?;
    let mut members = arena::HandleSpan::empty();

    while !input.at_punctuation(PunctuationKind::RightBrace) {
        match input.current_word_spelling() {
            Some("entry") => {
                let (_, after_entry) = input.take_identifier()?;
                if !after_entry.at_punctuation(PunctuationKind::Colon) {
                    return Err(input.error_here(
                        "`capability { entry ... }` was removed; declare a `boundary trait` and bind native targets with `Build::bind_native` in `build.omg`",
                    ));
                }
            }
            Some("state") if input.at_keyword(KeywordKind::State) => {
                input = input.take_keyword(KeywordKind::State, "state")?;
                let (state, rest) = parse_capability_state(syntax_trees, input)?;
                let handle = syntax_trees
                    .items
                    .append_capability_member(CapabilityMember::State(state));
                members.push_contiguous(handle);
                input = rest;
                continue;
            }
            _ => {}
        }

        let (field_name, rest) = input.take_identifier()?;
        let rest = rest.take_punctuation(PunctuationKind::Colon, ":")?;
        let (type_reference, rest) = parse_type_reference_handle(syntax_trees, rest)?;
        input = take_optional_semicolon(rest)?;
        let handle = syntax_trees
            .items
            .append_capability_member(CapabilityMember::Field(CapabilityField {
                name: field_name,
                type_reference,
            }));
        members.push_contiguous(handle);
    }

    input = input.take_punctuation(PunctuationKind::RightBrace, "}")?;
    Ok((CapabilityDefinition { name, members }, input))
}

fn parse_capability_state<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, CapabilityState> {
    let (signature, mut input) = parse_callable_signature(syntax_trees, input)?;
    let mut contracts = arena::HandleSpan::empty();

    let braced = input.at_punctuation(PunctuationKind::LeftBrace);
    if braced {
        input = input.after_raw_prefix(1);
    }
    while !stops_capability_state(input, braced) {
        let (contract, rest) = parse_capability_contract(syntax_trees, input)?;
        contracts.push_contiguous(syntax_trees.items.append_capability_contract(contract));
        input = rest;
    }
    if braced {
        input = input.after_raw_prefix(1);
    }

    Ok((
        CapabilityState {
            signature,
            contracts,
        },
        input,
    ))
}

// Only a braced state owns the closing brace. An unbraced state leaves
// the next member or the capability's closing brace to its caller.
fn stops_capability_state(input: Input<'_, '_>, braced: bool) -> bool {
    input.at_punctuation(PunctuationKind::RightBrace)
        || (!braced
            && (input.is_empty()
                || input.at_keyword(KeywordKind::State)
                || input.at_contextual("entry")))
}

fn parse_capability_contract<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, CapabilityContract> {
    let kind = match input.current_word_spelling() {
        Some("requires") => CapabilityContractKind::Requires,
        Some("ensures") => CapabilityContractKind::Ensures,
        Some("boundary") => {
            return Err(input.error_here(
                "trailing `boundary host` and `boundary Name` clauses were removed; declare `boundary trait` or `boundary machine` and bind native targets with `Build::bind_native` in `build.omg`",
            ));
        }
        _ => return Err(input.error_here("expected capability contract")),
    };
    let keyword_source_span = Some(input.current_source_span());
    let input = input.after_raw_prefix(1);
    let (facts, input) =
        parse_proof_facts_until(syntax_trees, input, capability_contract_terminator)?;
    let input = take_optional_semicolon(input)?;
    Ok((
        CapabilityContract {
            kind,
            keyword_source_span,
            binding: None,
            facts,
        },
        input,
    ))
}

fn capability_contract_terminator(input: Input<'_, '_>) -> bool {
    input.is_empty()
        || input.at_punctuation(PunctuationKind::Semicolon)
        || input.at_punctuation(PunctuationKind::RightBrace)
        || matches!(
            input.current_word_spelling(),
            Some("state" | "entry" | "requires" | "ensures" | "boundary")
        )
}
