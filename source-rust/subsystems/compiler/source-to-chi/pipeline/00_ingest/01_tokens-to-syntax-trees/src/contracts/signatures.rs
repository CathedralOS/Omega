// Parses operational and proof clauses (`requires`, `ensures`, `reaches`,
// `invokes`, `suspends`, `blocks`, `crashes`, `terminates?`, `stack`) on
// bodyless callable signatures.

use crate::contracts::effects::EffectRow;
use crate::contracts::facts::parse_proof_facts_until;
use crate::parameters::requirements::parse_machine_parameter_contracts;
use crate::token_input::cursor::Input;
use arena::HandleSpan;
use syntax_trees::SyntaxTrees;
use syntax_trees::item::{CapabilityContract, CapabilityContractKind};
use tokens::{KeywordKind, PunctuationKind};

fn signature_clause_boundary(input: Input<'_, '_>) -> bool {
    if input.is_empty()
        || matches!(
            input.first_punctuation(),
            Some(PunctuationKind::Semicolon | PunctuationKind::LeftBrace)
        )
    {
        return true;
    }
    match input.current_word_spelling() {
        Some("requires" | "ensures") => true,
        Some(
            "terminates" | "reaches" | "effects" | "invokes" | "suspends" | "blocks" | "crashes",
        ) => !input.clause_word_is_an_operand(),
        Some("stack") => input.at_same_stack_demand(),
        _ => false,
    }
}

// Default signature state: no explicit `reaches` row, promises no crash routes,
// and declares no crash clauses.
const DEFAULT_SIGNATURE_CONTRACT_AXES: language_core::CallableContractAxes =
    match language_core::CallableContractAxes::from_clauses(false, true, false) {
        Ok(axes) => axes,
        Err(_) => unreachable!(),
    };

pub(crate) struct SignatureClauses {
    pub service_reaches: HandleSpan<syntax_trees::types::TypeReferenceHandle>,
    pub service_reach_keyword_source_spans: Vec<source_text::SourceSpan>, // Non-empty iff at least one `reaches` clause was authored.
    pub service_reach_is_installation_bound: bool, // True iff `reaches <= Bound` was used; mutually exclusive with plain `reaches`.
    pub invokes: HandleSpan<syntax_trees::types::TypeReferenceHandle>,
    pub suspends_keyword_source_spans: Vec<source_text::SourceSpan>,
    pub blocks_keyword_source_spans: Vec<source_text::SourceSpan>,
    pub suspends: bool, // Mirrors `suspend_modality.is_possible()`.
    pub blocks: bool,   // Mirrors `block_modality.is_possible()`.
    pub suspend_modality: language_core::OperationalModality, // Defaults to `Never` when omitted.
    pub block_modality: language_core::OperationalModality, // Defaults to `Never` when omitted.
    pub admitted_same_stack_bytes: u64, // 0 means no `stack N bytes` clause was declared (positive values only).
    pub contracts: HandleSpan<CapabilityContract>,
    pub terminates_guarantee: bool, // True by default; only `terminates?` clears it.
    /// Per-axis ceiling state for `reaches` and `crashes`.
    pub contract_axes: language_core::CallableContractAxes,
}

impl SignatureClauses {
    #[inline]
    fn empty() -> Self {
        Self {
            service_reaches: HandleSpan::empty(),
            service_reach_keyword_source_spans: Vec::new(),
            service_reach_is_installation_bound: false,
            invokes: HandleSpan::empty(),
            suspends_keyword_source_spans: Vec::new(),
            blocks_keyword_source_spans: Vec::new(),
            suspends: false,
            blocks: false,
            suspend_modality: language_core::OperationalModality::Never,
            block_modality: language_core::OperationalModality::Never,
            admitted_same_stack_bytes: 0,
            contracts: HandleSpan::empty(),
            terminates_guarantee: true,
            contract_axes: DEFAULT_SIGNATURE_CONTRACT_AXES,
        }
    }
}

pub(crate) fn parse_signature_clauses<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    mut input: Input<'tokens, 'source>,
    type_parameters: HandleSpan<syntax_trees::item::TypeParameter>,
) -> Result<(SignatureClauses, Input<'tokens, 'source>), crate::errors::parse_error::ParseError> {
    if input.is_empty()
        || matches!(
            input.first_punctuation(),
            Some(PunctuationKind::LeftBrace | PunctuationKind::Semicolon)
        )
    {
        return Ok((SignatureClauses::empty(), input));
    }

    let mut service_reaches = EffectRow::default();
    let mut service_reach_keyword_source_spans = Vec::new();
    let mut service_reach_is_installation_bound = false;
    let mut invokes = EffectRow::default();
    let mut suspends_keyword_source_spans = Vec::new();
    let mut blocks_keyword_source_spans = Vec::new();
    let mut suspends = false;
    let mut blocks = false;
    let mut suspend_modality = language_core::OperationalModality::Never;
    let mut block_modality = language_core::OperationalModality::Never;
    let mut admitted_same_stack_bytes = 0;
    let mut contracts = Vec::new();
    let mut has_crash_routes = false;
    let mut terminates_guarantee = true;
    let mut terminates_question_declared = false;

    while !input.is_empty()
        && !matches!(
            input.first_punctuation(),
            Some(PunctuationKind::Semicolon | PunctuationKind::LeftBrace)
        )
    {
        if input.at_punctuation(PunctuationKind::RightBrace) {
            return Err(input.expected_one_of_here(&["`;`", "`{`"]));
        }

        match input.current_word_spelling() {
            Some("stack") if input.at_same_stack_demand() => {
                (admitted_same_stack_bytes, input) =
                    crate::contracts::effects::same_stack_demand(input, admitted_same_stack_bytes)?;
                continue;
            }
            Some("effects") => {
                return Err(input.error_here(
                    "the `effects` reach clause is retired; write `reaches <Service> + ...`",
                ));
            }
            Some("reaches") => {
                input = crate::contracts::effects::take_operational_reaches_clause(
                    syntax_trees,
                    input,
                    &mut service_reach_keyword_source_spans,
                    &mut service_reaches,
                    &mut service_reach_is_installation_bound,
                    signature_clause_boundary,
                )?;
                continue;
            }
            Some("invokes") => {
                input = input.take_contextual("invokes")?;
                let (binding, after_binding) =
                    crate::contracts::effects::parse_effect_reference(syntax_trees, input)?;
                invokes.push(binding);
                input = after_binding;
                continue;
            }
            Some("suspends") => {
                if !suspends_keyword_source_spans.is_empty() {
                    return Err(input.error_here("duplicate `suspends` operational clause"));
                }
                let keyword_source_span = Some(input.current_source_span());
                suspends_keyword_source_spans.push(input.current_source_span());
                let after_keyword = input.take_contextual("suspends")?;
                (suspend_modality, input) =
                    crate::contracts::effects::operational_modality(after_keyword)?;
                input = crate::contracts::effects::parse_optional_callback_delegation(
                    input,
                    syntax_trees::item::BoundaryDelegatedAxis::Suspends,
                    suspend_modality,
                    keyword_source_span,
                    &mut contracts,
                )?;
                suspends = suspend_modality.is_possible();
                continue;
            }
            Some("blocks") => {
                if !blocks_keyword_source_spans.is_empty() {
                    return Err(input.error_here("duplicate `blocks` operational clause"));
                }
                let keyword_source_span = Some(input.current_source_span());
                blocks_keyword_source_spans.push(input.current_source_span());
                let after_keyword = input.take_contextual("blocks")?;
                (block_modality, input) =
                    crate::contracts::effects::operational_modality(after_keyword)?;
                input = crate::contracts::effects::parse_optional_callback_delegation(
                    input,
                    syntax_trees::item::BoundaryDelegatedAxis::Blocks,
                    block_modality,
                    keyword_source_span,
                    &mut contracts,
                )?;
                blocks = block_modality.is_possible();
                continue;
            }
            Some("crashes") => {
                let keyword_source_span = Some(input.current_source_span());
                let after_keyword = input.take_contextual("crashes")?;
                let (modality, after_modality) =
                    crate::contracts::effects::operational_modality(after_keyword)?;
                if after_modality.at_contextual("none") {
                    return Err(after_modality.error_here_with_kind(
                        diagnostics::ParseRefusalKind::RetiredSyntax,
                        "`crashes none` is retired: omitting `crashes?` uniformly promises no crash routes",
                    ));
                }
                let (cause, after_cause) = after_modality.take_identifier()?;
                let cause = crate::contracts::effects::parse_crash_cause(&cause, after_cause)?;
                if let Some((delegation, rest)) =
                    crate::contracts::effects::try_parse_crash_callback_delegation(
                        syntax_trees,
                        after_cause,
                        cause,
                        modality,
                        keyword_source_span,
                    )?
                {
                    has_crash_routes = true;
                    contracts.push(delegation);
                    input = rest;
                    continue;
                }
                let (facts, rest) =
                    parse_proof_facts_until(syntax_trees, after_cause, signature_clause_boundary)?;
                has_crash_routes = true;
                contracts.push(CapabilityContract {
                    kind: CapabilityContractKind::Crashes { cause, modality },
                    keyword_source_span,
                    binding: None,
                    facts,
                });
                input = rest;
                continue;
            }
            Some(clause_word @ ("requires" | "ensures")) => {
                let keyword_source_span = Some(input.current_source_span());
                let after_keyword = input.take_contextual(clause_word)?;
                if clause_word == "requires" && after_keyword.at_keyword(KeywordKind::Machine) {
                    let ((), rest) =
                        parse_machine_parameter_contracts(syntax_trees, type_parameters, input)?;
                    input = rest;
                    continue;
                }
                let kind = if clause_word == "requires" {
                    CapabilityContractKind::Requires
                } else {
                    CapabilityContractKind::Ensures
                };
                input = after_keyword;
                let (binding, fact_input) = input.take_optional_label()?;
                let (facts, rest) = crate::contracts::facts::parse_required_proof_facts_until(
                    syntax_trees,
                    fact_input,
                    signature_clause_boundary,
                    false,
                )?;
                if binding.is_some() && facts.count() != 1 {
                    return Err(fact_input.error_here(
                        "a named bodyless-signature contract must contain exactly one proposition",
                    ));
                }
                contracts.push(CapabilityContract {
                    kind,
                    keyword_source_span,
                    binding,
                    facts,
                });
                input = rest;
                continue;
            }
            Some("terminates") => {
                let keyword_source_span = Some(input.current_source_span());
                input = input.take_contextual("terminates")?;
                if input.at_punctuation(PunctuationKind::Question) {
                    if terminates_question_declared {
                        return Err(input.error_here_with_kind(
                            diagnostics::ParseRefusalKind::InvalidClause,
                            "duplicate `terminates?` operational clause",
                        ));
                    }
                    input = input.take_punctuation(PunctuationKind::Question, "?")?;
                    input = crate::contracts::effects::parse_optional_callback_delegation(
                        input,
                        syntax_trees::item::BoundaryDelegatedAxis::Terminates,
                        language_core::OperationalModality::May,
                        keyword_source_span,
                        &mut contracts,
                    )?;
                    terminates_guarantee = false;
                    terminates_question_declared = true;
                    continue;
                }
                if input.at_contextual("by") {
                    return Err(input.error_here(
                        "`terminates by ...` is not allowed on a bodyless requirement; termination is the default and the implementation supplies the proof",
                    ));
                }
                return Err(input.error_here_with_kind(
                    diagnostics::ParseRefusalKind::RetiredSyntax,
                    "bare `terminates` is retired: termination is the uniform default — \
                     omit it to promise termination or write `terminates?` to opt out",
                ));
            }
            _ => {
                return Err(input.expected_one_of_here(&[
                    "`requires`",
                    "`ensures`",
                    "`reaches`",
                    "`invokes`",
                    "`suspends`",
                    "`suspends?`",
                    "`blocks`",
                    "`blocks?`",
                    "`crashes`",
                    "`crashes?`",
                    "`terminates?`",
                    "`;`",
                    "`{`",
                ]));
            }
        }
    }

    let contract_axes = language_core::CallableContractAxes::from_clauses(
        !service_reach_keyword_source_spans.is_empty(),
        !has_crash_routes,
        has_crash_routes,
    )
    .map_err(|message| input.error_here(message))?;
    let service_reaches = service_reaches.publish(syntax_trees);
    let invokes = invokes.publish(syntax_trees);
    let contracts = if contracts.is_empty() {
        HandleSpan::empty()
    } else {
        crate::contracts::effects::publish_capability_contracts(syntax_trees, contracts)
    };
    Ok((
        SignatureClauses {
            service_reaches,
            service_reach_keyword_source_spans,
            service_reach_is_installation_bound,
            invokes,
            suspends_keyword_source_spans,
            blocks_keyword_source_spans,
            suspends,
            blocks,
            suspend_modality,
            block_modality,
            admitted_same_stack_bytes,
            contracts,
            terminates_guarantee,
            contract_axes,
        },
        input,
    ))
}
