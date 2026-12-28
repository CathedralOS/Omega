// Parses operational contract clauses (`reaches`, `suspends`, `blocks`,
// `crashes`, `stack N bytes`) and buffers service rows before publishing them
// into the type-reference arena.

use crate::errors::parse_error::ParseError;
use syntax_trees::types::TypeReferenceHandle;

// Nested applications publish arguments before the enclosing effect row.
// Keep its first handle inline so a single service needs no scratch allocation.
#[derive(Default)]
pub(crate) struct EffectRow {
    first: TypeReferenceHandle, // Invalid until the first service is pushed; avoids a Vec alloc for 0–1 services.
    additional: Vec<TypeReferenceHandle>, // Overflow handles after `first`; empty for single-service rows.
}

impl EffectRow {
    pub(crate) fn push(&mut self, reference: TypeReferenceHandle) {
        if self.first.is_valid() {
            self.additional.push(reference);
        } else {
            self.first = reference;
        }
    }

    pub(crate) fn publish(
        self,
        trees: &mut syntax_trees::SyntaxTrees,
    ) -> arena::HandleSpan<TypeReferenceHandle> {
        if !self.first.is_valid() {
            return arena::HandleSpan::empty();
        }
        trees
            .type_references
            .insert_type_reference_handles(std::iter::once(self.first).chain(self.additional))
    }
}

/// A `?` suffix relaxes the operational clause to `May` (`{ no, yes }`);
/// the bare keyword asserts `Must` (`{ yes }`).
pub(crate) fn operational_modality<'tokens, 'source>(
    input: crate::token_input::cursor::Input<'tokens, 'source>,
) -> crate::token_input::cursor::ParseResult<'tokens, 'source, language_core::OperationalModality> {
    use language_core::OperationalModality;
    use tokens::PunctuationKind;
    if input.at_punctuation(PunctuationKind::Question) {
        Ok((
            OperationalModality::May,
            input.take_punctuation(PunctuationKind::Question, "?")?,
        ))
    } else {
        Ok((OperationalModality::Must, input))
    }
}

pub(crate) fn parse_crash_cause<'tokens, 'source>(
    cause: &syntax_trees::identifier::Identifier,
    after_cause: crate::token_input::cursor::Input<'tokens, 'source>,
) -> Result<syntax_trees::item::CrashCause, ParseError> {
    use syntax_trees::item::CrashCause;
    match cause.as_str(&after_cause) {
        "Trap" => Ok(CrashCause::Trap),
        "Abort" => Ok(CrashCause::Abort),
        _ => Err(after_cause.error_here(format!(
            "unknown crash cause `{}`; expected `Trap` or `Abort`",
            cause.as_str(&after_cause)
        ))),
    }
}

pub(crate) fn reject_retired_operational_reach(
    service: &syntax_trees::identifier::Identifier,
    input: crate::token_input::cursor::Input<'_, '_>,
) -> Result<(), ParseError> {
    let replacement = match service.as_str(&input) {
        "Suspend" => Some("suspends"),
        "Block" | "thread_block" => Some("blocks"),
        "sync_wait" => Some("the appropriate independent `suspends` and/or `blocks` clause"),
        _ => None,
    };
    let Some(replacement) = replacement else {
        return Ok(());
    };
    Err(input.error_here(format!(
        "`reaches {}` is invalid: `reaches` contains boundary-service identities only; write `{replacement}` as an independent operational clause",
        service.as_str(&input)
    )))
}

pub(crate) fn parse_effect_reference<'tokens, 'source>(
    trees: &mut syntax_trees::SyntaxTrees,
    input: crate::token_input::cursor::Input<'tokens, 'source>,
) -> crate::token_input::cursor::ParseResult<'tokens, 'source, TypeReferenceHandle> {
    let (name, rest) = input.take_path_head()?;
    crate::types::references::parse_named_type_reference(
        trees,
        name,
        rest,
        crate::types::references::TypePosition::WithoutDomainSuffix,
    )
}

fn take_service_reach_row_member<'tokens, 'source>(
    trees: &mut syntax_trees::SyntaxTrees,
    input: crate::token_input::cursor::Input<'tokens, 'source>,
    service_reaches: &mut EffectRow,
) -> Result<crate::token_input::cursor::Input<'tokens, 'source>, ParseError> {
    use tokens::PunctuationKind;
    let (service, rest) = input.take_path_head()?;
    reject_retired_operational_reach(&service, rest)?;
    let (reference, mut input) = crate::types::references::parse_named_type_reference(
        trees,
        service,
        rest,
        crate::types::references::TypePosition::WithoutDomainSuffix,
    )?;
    service_reaches.push(reference);
    if input.at_punctuation(PunctuationKind::Comma) {
        input = input.take_punctuation(PunctuationKind::Comma, ",")?;
    } else if input.at_punctuation(PunctuationKind::Plus) {
        input = input.take_punctuation(PunctuationKind::Plus, "+")?;
    }
    Ok(input)
}

pub(crate) fn take_operational_reaches_clause<'tokens, 'source>(
    trees: &mut syntax_trees::SyntaxTrees,
    input: crate::token_input::cursor::Input<'tokens, 'source>,
    service_reach_keyword_source_spans: &mut Vec<source_text::SourceSpan>,
    service_reaches: &mut EffectRow,
    service_reach_is_installation_bound: &mut bool,
    at_clause_boundary: impl Fn(crate::token_input::cursor::Input<'_, '_>) -> bool,
) -> Result<crate::token_input::cursor::Input<'tokens, 'source>, ParseError> {
    use tokens::PunctuationKind;
    service_reach_keyword_source_spans.push(input.current_source_span());
    let mut input = input.take_contextual("reaches")?;
    if input.at_punctuation(PunctuationKind::LessEqual) {
        if *service_reach_is_installation_bound || service_reaches.first.is_valid() {
            return Err(input.error_here(
                "an installation-bound reach row must be declared once as `reaches <= Bound`",
            ));
        }
        *service_reach_is_installation_bound = true;
        input = input.take_punctuation(PunctuationKind::LessEqual, "<=")?;
    } else if *service_reach_is_installation_bound {
        return Err(input.error_here(
            "an installation-bound reach bound cannot be combined with another `reaches` clause",
        ));
    }
    if !*service_reach_is_installation_bound && input.at_contextual("none") {
        let after_none = input.take_contextual("none")?;
        if !at_clause_boundary(after_none) {
            return Err(after_none.error_here(
                    "`reaches none` admits no service members; write `reaches <Service> + ...` to name services",
                ));
        }
        return Ok(after_none);
    }
    if at_clause_boundary(input) {
        let message = if *service_reach_is_installation_bound {
            "an installation-bound reach row requires a nonempty upper bound after `reaches <=`"
        } else {
            "expected a service after `reaches`; write `reaches none` for an empty reach ceiling"
        };
        return Err(input.error_here(message));
    }
    while !at_clause_boundary(input) {
        input = take_service_reach_row_member(trees, input, service_reaches)?;
    }
    Ok(input)
}

pub(crate) fn publish_capability_contracts(
    syntax_trees: &mut syntax_trees::SyntaxTrees,
    contracts: Vec<syntax_trees::item::CapabilityContract>,
) -> arena::HandleSpan<syntax_trees::item::CapabilityContract> {
    let mut span = arena::HandleSpan::empty();
    for contract in contracts {
        span.push_contiguous(syntax_trees.items.append_capability_contract(contract));
    }
    span
}

pub(crate) fn same_stack_demand<'tokens, 'source>(
    input: crate::token_input::cursor::Input<'tokens, 'source>,
    already_declared: u64,
) -> crate::token_input::cursor::ParseResult<'tokens, 'source, u64> {
    if already_declared != 0 {
        return Err(input.error_here("duplicate `stack N bytes` clause"));
    }
    let number = input.take_contextual("stack")?;
    let (bytes, after_number) = number.take_integer()?;
    if bytes <= 0 {
        return Err(number.error_here(
            "`stack` demand must be a positive byte count; zero does not admit a foreign leaf",
        ));
    }
    Ok((bytes as u64, after_number.take_contextual("bytes")?))
}

/// Parses optional `from Binder` or `from A + B` static-callback delegation
/// following a relaxed (`?`) `suspends?`, `blocks?`, or `terminates?` clause.
pub(crate) fn parse_optional_callback_delegation<'tokens, 'source>(
    input: crate::token_input::cursor::Input<'tokens, 'source>,
    axis: syntax_trees::item::BoundaryDelegatedAxis,
    modality: language_core::OperationalModality,
    keyword_source_span: Option<source_text::SourceSpan>,
    contracts: &mut Vec<syntax_trees::item::CapabilityContract>,
) -> Result<crate::token_input::cursor::Input<'tokens, 'source>, ParseError> {
    use syntax_trees::item::{CapabilityContract, CapabilityContractKind};
    use tokens::PunctuationKind;

    if !input.at_contextual("from") {
        return Ok(input);
    }
    if modality != language_core::OperationalModality::May {
        return Err(input.error_here_with_kind(
            diagnostics::ParseRefusalKind::InvalidClause,
            "`from <Callback>` delegation is permitted only on relaxed (`?`) operational clauses on bodyless boundary declarations",
        ));
    }
    let mut rest = input.take_contextual("from")?;
    loop {
        let (binder, next) = rest.take_identifier()?;
        contracts.push(CapabilityContract {
            kind: CapabilityContractKind::CallbackDelegation {
                axis,
                mapped: false,
            },
            keyword_source_span,
            binding: Some(binder),
            facts: arena::HandleSpan::empty(),
        });
        if next.at_punctuation(PunctuationKind::Plus) {
            rest = next.take_punctuation(PunctuationKind::Plus, "+")?;
        } else {
            return Ok(next);
        }
    }
}

/// Attempts to parse `from Binder` or `from Binder(arg1, ...)` immediately
/// after `crashes? Cause`. Uses 1-token lookahead after `from` so a guard
/// expression starting with a parameter named `from` (e.g. `from == 0u64`)
/// still parses as an ordinary crash guard.
pub(crate) fn try_parse_crash_callback_delegation<'tokens, 'source>(
    syntax_trees: &mut syntax_trees::SyntaxTrees,
    input: crate::token_input::cursor::Input<'tokens, 'source>,
    cause: syntax_trees::item::CrashCause,
    modality: language_core::OperationalModality,
    keyword_source_span: Option<source_text::SourceSpan>,
) -> Result<
    Option<(
        syntax_trees::item::CapabilityContract,
        crate::token_input::cursor::Input<'tokens, 'source>,
    )>,
    ParseError,
> {
    use syntax_trees::item::{
        BoundaryDelegatedAxis, CapabilityContract, CapabilityContractKind, ProofFact,
    };
    use tokens::PunctuationKind;

    if !input.at_contextual("from") {
        return Ok(None);
    }
    let after_from = input.take_contextual("from")?;
    if !after_from.at_identifier() {
        return Ok(None);
    }
    if modality != language_core::OperationalModality::May {
        return Err(input.error_here_with_kind(
            diagnostics::ParseRefusalKind::InvalidClause,
            "`from <Callback>` delegation is permitted only on `crashes? <Cause>`, not bare `crashes <Cause>`",
        ));
    }
    let (binder, mut rest) = after_from.take_identifier()?;
    let (mapped, facts) = if rest.at_punctuation(PunctuationKind::LeftParen) {
        let argument_start = rest;
        let (arguments, after_arguments) = crate::expressions::parse::parse_expression_list(
            syntax_trees,
            rest,
            crate::expressions::parse::ListKind::TypeApplication,
        )?;
        let span = argument_start.source_span_until(after_arguments);
        let handles: Vec<_> = syntax_trees
            .expressions
            .expression_handles(arguments)
            .to_vec();
        let mut fact_span = arena::HandleSpan::empty();
        for expression in handles {
            let handle = syntax_trees
                .items
                .append_proof_fact(ProofFact::Expression(expression));
            syntax_trees.items.set_proof_fact_source_span(handle, span);
            fact_span.push_contiguous(handle);
        }
        rest = after_arguments;
        (true, fact_span)
    } else {
        (false, arena::HandleSpan::empty())
    };
    Ok(Some((
        CapabilityContract {
            kind: CapabilityContractKind::CallbackDelegation {
                axis: BoundaryDelegatedAxis::Crashes(cause),
                mapped,
            },
            keyword_source_span,
            binding: Some(binder),
            facts,
        },
        rest,
    )))
}

pub(crate) fn callback_delegation_span(
    syntax_trees: &syntax_trees::SyntaxTrees,
    contracts: arena::HandleSpan<syntax_trees::item::CapabilityContract>,
) -> Option<source_text::SourceSpan> {
    syntax_trees
        .items
        .capability_contracts(contracts)
        .iter()
        .find(|contract| {
            matches!(
                contract.kind,
                syntax_trees::item::CapabilityContractKind::CallbackDelegation { .. }
            )
        })
        .map(|contract| {
            contract
                .keyword_source_span
                .or_else(|| contract.binding.as_ref().map(|id| id.source_span()))
                .unwrap_or_default()
        })
}

#[cfg(test)]
mod tests {
    use syntax_trees::item::{
        BoundaryDelegatedAxis, CapabilityContractKind, CrashCause, Item, ProofFact,
    };

    #[test]
    fn parses_boundary_callback_delegations_and_disambiguates_from_guard_parameter() {
        let parsed = crate::tests::parse_source(
            r#"
            data Worker = machine(x: u64) -> u64 suspends? blocks? crashes? Trap crashes? Abort terminates?;

            boundary machine run_both<const A: Worker, const B: Worker>(x: u64) -> u64
                suspends? from A
                blocks? from A + B
                crashes? Trap
                crashes? Abort from A(x)
                crashes? Abort from B
                terminates? from A + B;

            boundary trait Runner {
                machine step<const F: Worker>(from: u64, x: u64) -> u64
                    reaches none
                    blocks? from F
                    crashes? Trap from == 0u64
                    crashes? Abort from F(x + 1u64);
            }
            "#,
        );

        let mut delegations = Vec::new();
        let mut trap_guard_seen = false;
        for item in parsed.root_items() {
            match item {
                Item::Machine(machine) if machine.name.as_str(&parsed) == "run_both" => {
                    assert!(machine.suspends);
                    assert!(machine.blocks);
                    assert!(!machine.terminates_guarantee);
                    for contract in parsed.items.capability_contracts(machine.contracts) {
                        if let CapabilityContractKind::CallbackDelegation { axis, mapped } =
                            contract.kind
                        {
                            let binder = contract.binding.as_ref().unwrap().as_str(&parsed);
                            let proof_fact_count = parsed.items.proof_facts(contract.facts).len();
                            delegations.push((axis, mapped, binder.to_owned(), proof_fact_count));
                        }
                    }
                }
                Item::Trait(trait_def) if trait_def.name.as_str(&parsed) == "Runner" => {
                    let signature = parsed
                        .items
                        .state_signature(parsed.items.state_signatures(trait_def.machines)[0]);
                    for contract in parsed.items.capability_contracts(signature.contracts) {
                        match contract.kind {
                            CapabilityContractKind::Crashes {
                                cause: CrashCause::Trap,
                                ..
                            } => {
                                let facts = parsed.items.proof_facts(contract.facts);
                                assert_eq!(facts.len(), 1);
                                assert!(matches!(facts[0], ProofFact::Expression(_)));
                                trap_guard_seen = true;
                            }
                            CapabilityContractKind::CallbackDelegation { axis, mapped } => {
                                let binder = contract.binding.as_ref().unwrap().as_str(&parsed);
                                let proof_fact_count =
                                    parsed.items.proof_facts(contract.facts).len();
                                delegations.push((
                                    axis,
                                    mapped,
                                    binder.to_owned(),
                                    proof_fact_count,
                                ));
                            }
                            CapabilityContractKind::Ensures
                            | CapabilityContractKind::EnsuresForResultCase { .. }
                            | CapabilityContractKind::Requires
                            | CapabilityContractKind::Crashes { .. } => {}
                        }
                    }
                }
                Item::Capability(_)
                | Item::Conformance(_)
                | Item::Const(_)
                | Item::Data(_)
                | Item::Domain(_)
                | Item::Measure(_)
                | Item::Package(_)
                | Item::Use(_)
                | Item::Machine(_)
                | Item::Trait(_)
                | Item::TypeAlias(_) => {}
            }
        }

        assert!(
            trap_guard_seen,
            "`crashes? Trap from == 0u64` must parse as an ordinary crash guard"
        );
        assert_eq!(
            delegations,
            vec![
                (BoundaryDelegatedAxis::Suspends, false, "A".to_owned(), 0),
                (BoundaryDelegatedAxis::Blocks, false, "A".to_owned(), 0),
                (BoundaryDelegatedAxis::Blocks, false, "B".to_owned(), 0),
                (
                    BoundaryDelegatedAxis::Crashes(CrashCause::Abort),
                    true,
                    "A".to_owned(),
                    1
                ),
                (
                    BoundaryDelegatedAxis::Crashes(CrashCause::Abort),
                    false,
                    "B".to_owned(),
                    0
                ),
                (BoundaryDelegatedAxis::Terminates, false, "A".to_owned(), 0),
                (BoundaryDelegatedAxis::Terminates, false, "B".to_owned(), 0),
                (BoundaryDelegatedAxis::Blocks, false, "F".to_owned(), 0),
                (
                    BoundaryDelegatedAxis::Crashes(CrashCause::Abort),
                    true,
                    "F".to_owned(),
                    1
                ),
            ]
        );
    }

    #[test]
    fn rejects_callback_delegation_on_must_clauses_and_non_boundary_declarations() {
        for source in [
            "boundary machine f<const A: W>() suspends from A;",
            "boundary machine f<const A: W>() blocks from A;",
            "boundary machine f<const A: W>() crashes Abort from A;",
            "machine f<const A: W>() suspends? from A {}",
            "machine f<const A: W>() crashes? Abort from A {}",
            "trait Ordinary { machine f<const A: W>() blocks? from A; }",
            "boundary machine f<const A: W>() satisfies T::f suspends? from A;",
            "data Bad = machine() suspends? from B;",
        ] {
            let error = crate::tests::parse_error(source);
            assert!(
                error.message.contains("from <Callback>"),
                "expected callback-delegation rejection for `{source}`, got: {error:?}"
            );
        }
    }
}
