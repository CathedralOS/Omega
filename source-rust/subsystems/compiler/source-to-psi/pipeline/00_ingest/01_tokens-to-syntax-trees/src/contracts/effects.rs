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
        "Suspend" => "suspends",
        "Block" | "thread_block" => "blocks",
        "sync_wait" => "the appropriate independent `suspends` and/or `blocks` clause",
        _ => return Ok(()),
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
