// Parses machine header clauses—termination, ranking witnesses, service reach, `invokes`,
// suspension/blocking modalities, stack bounds, crash routes, `requires`/`ensures`, and
// return type—while rejecting retired clause spellings.

use crate::contracts::effects::EffectRow;
use crate::errors::parse_error::ParseError;
use crate::expressions::parse::{
    ListKind, parse_expression_handle_without_struct_literals_or_membership, parse_expression_list,
};
use crate::parameters::callable::parse_optional_return_type;
use crate::parameters::requirements::parse_machine_parameter_contracts;
use crate::token_input::cursor::{Input, ParseResult, parse_path_handle_span};
use arena::HandleSpan;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::ExpressionNode;
use syntax_trees::expression::TableRangeExpression;
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{CapabilityContract, CapabilityContractKind, CrashCause};
use tokens::{KeywordKind, PunctuationKind};

pub(crate) struct MachineClauses {
    pub terminates_guarantee: bool, // Defaults to `true` (uniform termination) unless `terminates?` is declared.
    pub ranking_subjects: HandleSpan<syntax_trees::expression::ExpressionHandle>,
    pub ranking_view: HandleSpan<Identifier>,
    pub ranking_view_arguments: HandleSpan<syntax_trees::expression::ExpressionHandle>,
    pub ranking_range: syntax_trees::expression::ExpressionHandle, // Invalid handle when no `in <start>..<end>` bound was written.
    pub service_reach_keyword_source_spans: Vec<source_text::SourceSpan>,
    pub service_reach_is_installation_bound: bool,
    pub service_reaches: HandleSpan<syntax_trees::types::TypeReferenceHandle>,
    pub invokes: HandleSpan<syntax_trees::types::TypeReferenceHandle>,
    pub suspends_keyword_source_spans: Vec<source_text::SourceSpan>,
    pub blocks_keyword_source_spans: Vec<source_text::SourceSpan>,
    pub suspends: bool,
    pub blocks: bool,
    pub suspend_modality: language_core::OperationalModality,
    pub block_modality: language_core::OperationalModality,
    pub contracts: HandleSpan<CapabilityContract>,
    pub return_type: syntax_trees::types::TypeReferenceHandle, // Invalid handle when the header omits `-> Type`.
    pub admitted_same_stack_bytes: u64,
    pub same_stack_clause_span: Option<source_text::SourceSpan>,
    pub assembly_verbatim: bool,
    /// True when the header declared no crash routes (the uniform default).
    pub declares_no_crash_route: bool,
}

type RankedSubjects = (
    HandleSpan<syntax_trees::expression::ExpressionHandle>,
    HandleSpan<Identifier>,
    HandleSpan<syntax_trees::expression::ExpressionHandle>,
    syntax_trees::expression::ExpressionHandle,
);

pub(crate) fn parse_machine_clauses<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    mut input: Input<'tokens, 'source>,
    type_parameters: HandleSpan<syntax_trees::item::TypeParameter>,
    allow_assembly_body_clauses: bool,
    has_satisfies: bool,
) -> ParseResult<'tokens, 'source, MachineClauses> {
    let mut terminates_guarantee = true;
    let mut terminates_question_declared = false;
    let mut ranking_subjects = HandleSpan::empty();
    let mut ranking_view = HandleSpan::empty();
    let mut ranking_view_arguments = HandleSpan::empty();
    let mut ranking_range = syntax_trees::expression::ExpressionHandle::invalid();
    let mut service_reach_keyword_source_spans = Vec::new();
    let mut service_reach_is_installation_bound = false;
    let mut service_reaches = EffectRow::default();
    let mut invokes = EffectRow::default();
    let mut suspends_keyword_source_spans = Vec::new();
    let mut blocks_keyword_source_spans = Vec::new();
    let mut suspends = false;
    let mut blocks = false;
    let mut suspend_modality = language_core::OperationalModality::Never;
    let mut block_modality = language_core::OperationalModality::Never;
    let mut contracts = Vec::new();
    let mut outcome_case_groups = Vec::<String>::new();
    let mut public_selector_indices = Vec::<usize>::new();
    let mut return_type = syntax_trees::types::TypeReferenceHandle::invalid();
    let mut admitted_same_stack_bytes = 0u64;
    let mut same_stack_clause_span = None;
    let mut assembly_verbatim = false;

    while !input.at_punctuation(PunctuationKind::LeftBrace)
        && !input.at_punctuation(PunctuationKind::Semicolon)
    {
        match input.current_word_spelling() {
            Some("registers" | "clobbers") if allow_assembly_body_clauses => break,
            Some("verbatim") if !input.clause_word_is_an_operand() => {
                if !allow_assembly_body_clauses {
                    return Err(input.error_here_with_kind(
                        diagnostics::ParseRefusalKind::InvalidClause,
                        "`verbatim` is valid only on `asm machine` declarations",
                    ));
                }
                if assembly_verbatim {
                    return Err(input.error_here_with_kind(
                        diagnostics::ParseRefusalKind::InvalidClause,
                        "duplicate `verbatim` assembly clause",
                    ));
                }
                assembly_verbatim = true;
                input = input.take_contextual("verbatim")?;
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
                    if !ranking_subjects.is_empty() {
                        return Err(input.error_here_with_kind(
                            diagnostics::ParseRefusalKind::InvalidClause,
                            "`terminates?` cannot be combined with a `terminates by` ranking witness",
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
                    if terminates_question_declared {
                        return Err(input.error_here_with_kind(
                            diagnostics::ParseRefusalKind::InvalidClause,
                            "`terminates by` cannot be combined with `terminates?`",
                        ));
                    }
                    let by_input = input.take_contextual("by")?;
                    let ((clause_subjects, clause_view, clause_view_arguments, clause_range), rest) =
                        parse_ranked_subjects(syntax_trees, by_input)?;
                    input = rest;
                    ranking_subjects = clause_subjects;
                    ranking_view = clause_view;
                    ranking_view_arguments = clause_view_arguments;
                    ranking_range = clause_range;
                    continue;
                }
                if input.at_retired_ranking_block() {
                    return Err(input.error_here_with_kind(
                        diagnostics::ParseRefusalKind::RetiredSyntax,
                        "the `terminates { decreases ...; }` block form is retired (decision 23): \
                     attach the ranking witness to the guarantee as `terminates by \
                     <subjects> [-> View] [in <range>]`",
                    ));
                }
                return Err(input.error_here_with_kind(
                    diagnostics::ParseRefusalKind::RetiredSyntax,
                    "bare `terminates` is retired: termination is the uniform default — \
                     omit it to promise termination, write `terminates?` to opt out, or \
                     write `terminates by <subjects> [-> View]` for a cyclic witness",
                ));
            }
            Some("decreases") => {
                return Err(input.error_here_with_kind(
                    diagnostics::ParseRefusalKind::RetiredSyntax,
                    "a standalone `decreases` clause is retired (decision 23): \
                     attach the ranking witness to the guarantee as `terminates by \
                     <subjects> [-> View] [in <range>]`",
                ));
            }
            Some("increases") => {
                return Err(input.error_here_with_kind(
                    diagnostics::ParseRefusalKind::RetiredSyntax,
                    "a standalone `increases` clause is retired (decision 23): \
                     select a bounded ranking view with `terminates by \
                     <subject> -> Nat::IncreasingTo(<bound>)`",
                ));
            }
            Some("effects") => {
                return Err(input.error_here_with_kind(
                    diagnostics::ParseRefusalKind::RetiredSyntax,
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
                    machine_reaches_clause_boundary,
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
                    return Err(input.error_here_with_kind(
                        diagnostics::ParseRefusalKind::InvalidClause,
                        "duplicate `suspends` operational clause",
                    ));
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
                    return Err(input.error_here_with_kind(
                        diagnostics::ParseRefusalKind::InvalidClause,
                        "duplicate `blocks` operational clause",
                    ));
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
            Some("stack") if input.at_same_stack_demand() => {
                same_stack_clause_span = Some(input.current_source_span());
                (admitted_same_stack_bytes, input) =
                    crate::contracts::effects::same_stack_demand(input, admitted_same_stack_bytes)?;
                continue;
            }
            Some("crashes") => {
                let keyword_source_span = Some(input.current_source_span());
                let ((cause, modality), after_header) = parse_crash_header(input)?;
                if let Some((delegation, rest)) =
                    crate::contracts::effects::try_parse_crash_callback_delegation(
                        syntax_trees,
                        after_header,
                        cause,
                        modality,
                        keyword_source_span,
                    )?
                {
                    contracts.push(delegation);
                    input = rest;
                    continue;
                }
                let (facts, rest) =
                    crate::contracts::facts::parse_proof_facts_until_with_machine_semicolon(
                        syntax_trees,
                        after_header,
                        |input| {
                            input.at_punctuation(PunctuationKind::LeftBrace)
                                || input.at_punctuation(PunctuationKind::Semicolon)
                                || machine_contract_fact_boundary(input)
                        },
                        true,
                    )?;
                contracts.push(CapabilityContract {
                    kind: CapabilityContractKind::Crashes { cause, modality },
                    keyword_source_span,
                    binding: None,
                    facts,
                });
                input = rest;
                continue;
            }
            Some("boundary") => {
                return Err(input.error_here(
                    "trailing `boundary host` and `boundary Name` clauses were removed; declare `boundary trait` or `boundary machine` and bind native targets with `Build::bind_native` in `build.omg`",
                ));
            }
            Some("requires")
                if input
                    .take_contextual("requires")?
                    .at_keyword(KeywordKind::Machine) =>
            {
                let ((), rest) =
                    parse_machine_parameter_contracts(syntax_trees, type_parameters, input)?;
                input = rest;
                continue;
            }
            Some(clause_word @ ("requires" | "ensures")) => {
                let keyword_source_span = Some(input.current_source_span());
                let kind = if clause_word == "requires" {
                    input = input.take_contextual("requires")?;
                    CapabilityContractKind::Requires
                } else {
                    input = input.take_contextual("ensures")?;
                    CapabilityContractKind::Ensures
                };
                if matches!(kind, CapabilityContractKind::Ensures)
                    && outcome_case_path_followed_by_arrow(input)?
                {
                    let ((group_contracts, group_name), rest) =
                        parse_outcome_specific_ensures_group(
                            syntax_trees,
                            input,
                            keyword_source_span,
                        )?;
                    if outcome_case_groups
                        .iter()
                        .any(|existing| existing == &group_name)
                    {
                        return Err(input.error_here(format!(
                            "duplicate outcome-specific ensures group for `{group_name}`"
                        )));
                    }
                    outcome_case_groups.push(group_name);
                    for contract in group_contracts {
                        let has_selector = if let Some(binding) = contract.binding.as_ref() {
                            let selector_text = binding.as_str(syntax_trees);
                            if public_selector_indices.iter().any(|&slot| {
                                contracts[slot].binding.as_ref().is_some_and(|existing| {
                                    existing.as_str(syntax_trees) == selector_text
                                })
                            }) {
                                return Err(input.error_here(format!(
                                    "duplicate machine-wide public ensures selector `{selector_text}`"
                                )));
                            }
                            true
                        } else {
                            false
                        };
                        let slot = contracts.len();
                        contracts.push(contract);
                        if has_selector {
                            public_selector_indices.push(slot);
                        }
                    }
                    input = rest;
                    continue;
                }
                if matches!(kind, CapabilityContractKind::Ensures) {
                    reject_ambiguous_outcome_specific_ensures(input)?;
                }
                let (binding, fact_input) = input.take_optional_label()?;
                if kind == CapabilityContractKind::Requires && binding.is_some() {
                    return Err(input.error_here(
                        "named requires evidence is retired; supply a theorem parameter or constrained data",
                    ));
                }
                let (facts, rest) = crate::contracts::facts::parse_required_proof_facts_until(
                    syntax_trees,
                    fact_input,
                    |input| {
                        input.at_punctuation(PunctuationKind::LeftBrace)
                            || machine_contract_fact_boundary(input)
                            || (allow_assembly_body_clauses
                                && matches!(
                                    input.current_word_spelling(),
                                    Some("registers" | "clobbers" | "verbatim")
                                )
                                && !input.clause_word_is_an_operand())
                    },
                    true,
                )?;
                if binding.is_some() && facts.count() != 1 {
                    return Err(fact_input.error_here(
                        "a named requires or ensures clause must contain exactly one proposition",
                    ));
                }
                let has_selector = if matches!(kind, CapabilityContractKind::Ensures)
                    && let Some(binding) = binding.as_ref()
                {
                    let selector_text = binding.as_str(syntax_trees);
                    if public_selector_indices.iter().any(|&slot| {
                        contracts[slot]
                            .binding
                            .as_ref()
                            .is_some_and(|existing| existing.as_str(syntax_trees) == selector_text)
                    }) {
                        return Err(fact_input.error_here(format!(
                            "duplicate machine-wide public ensures selector `{selector_text}`"
                        )));
                    }
                    true
                } else {
                    false
                };
                let slot = contracts.len();
                contracts.push(CapabilityContract {
                    kind,
                    keyword_source_span,
                    binding,
                    facts,
                });
                if has_selector {
                    public_selector_indices.push(slot);
                }
                input = rest;
                continue;
            }
            Some("satisfies") if has_satisfies => {
                return Err(ParseError::with_kind(
                    diagnostics::ParseRefusalKind::RetiredSyntax,
                    "a machine can declare at most one requirement; bind multiple requirements with a selection row or `(machine satisfies Trait::member)`",
                    input.current_source_span(),
                ));
            }
            _ => {
                if input.at_punctuation(PunctuationKind::Arrow) {
                    let (parsed, rest) = parse_optional_return_type(syntax_trees, input)?;
                    return_type = parsed;
                    input = rest;
                    continue;
                }

                return Err(input.expected_one_of_here(&[
                    "`terminates`",
                    "`decreases`",
                    "`reaches`",
                    "`invokes <binding>`",
                    "`suspends`",
                    "`blocks`",
                    "`crashes <Cause>`",
                    "`boundary`",
                    "`requires`",
                    "`ensures`",
                    "`->`",
                    "`{`",
                ]));
            }
        }
    }

    let declares_no_crash_route = !contracts.iter().any(|contract: &CapabilityContract| {
        matches!(
            contract.kind,
            CapabilityContractKind::Crashes { .. }
                | CapabilityContractKind::CallbackDelegation {
                    axis: syntax_trees::item::BoundaryDelegatedAxis::Crashes(_),
                    ..
                }
        )
    });
    Ok((
        MachineClauses {
            terminates_guarantee,
            ranking_subjects,
            ranking_view,
            ranking_view_arguments,
            ranking_range,
            service_reach_keyword_source_spans,
            service_reach_is_installation_bound,
            service_reaches: service_reaches.publish(syntax_trees),
            invokes: invokes.publish(syntax_trees),
            suspends_keyword_source_spans,
            blocks_keyword_source_spans,
            suspends,
            blocks,
            suspend_modality,
            block_modality,
            contracts: crate::contracts::effects::publish_capability_contracts(
                syntax_trees,
                contracts,
            ),
            return_type,
            admitted_same_stack_bytes,
            same_stack_clause_span,
            assembly_verbatim,
            declares_no_crash_route,
        },
        input,
    ))
}

fn machine_contract_fact_boundary(input: Input<'_, '_>) -> bool {
    if input.is_empty() || input.at_punctuation(PunctuationKind::Semicolon) {
        return true;
    }
    match input.current_word_spelling() {
        Some("machine" | "data" | "use" | "requires" | "ensures" | "satisfies") => true,
        // Contextual clause keywords can also appear as ordinary identifiers inside a
        // proof fact; only end the fact list when the word is not in operand position.
        Some(
            "terminates" | "decreases" | "reaches" | "effects" | "invokes" | "suspends" | "blocks"
            | "crashes" | "boundary" | "verbatim",
        ) => !input.clause_word_is_an_operand(),
        Some("stack") => input.at_same_stack_demand(),
        _ => false,
    }
}

fn outcome_case_path_followed_by_arrow(input: Input<'_, '_>) -> Result<bool, ParseError> {
    if !input.at_name_like() {
        return Ok(false);
    }
    let (_, mut rest) = input.take_identifier()?;
    let mut member_count = 1usize;
    while rest.at_path_member() {
        rest = rest.take_path_separator()?;
        let (_, next) = rest.take_identifier()?;
        rest = next;
        member_count += 1;
    }
    Ok(member_count >= 2 && rest.at_punctuation(PunctuationKind::Arrow))
}

fn reject_ambiguous_outcome_specific_ensures(input: Input<'_, '_>) -> Result<(), ParseError> {
    let mut tokens = input.iter_tokens();
    let mut paren_depth = 0usize;
    let mut bracket_depth = 0usize;
    let mut brace_depth = 0usize;
    let mut saw_equal_equal = false;
    let mut saw_group_open = false;
    while let Some(token) = tokens.next() {
        match token.punctuation() {
            Some(PunctuationKind::Semicolon) => return Ok(()),
            Some(PunctuationKind::LeftParen) => {
                saw_group_open = true;
                paren_depth += 1;
            }
            Some(PunctuationKind::RightParen) => {
                paren_depth = paren_depth.saturating_sub(1);
            }
            Some(PunctuationKind::LeftBracket) => {
                bracket_depth += 1;
            }
            Some(PunctuationKind::RightBracket) => {
                bracket_depth = bracket_depth.saturating_sub(1);
            }
            Some(PunctuationKind::LeftBrace) => {
                saw_group_open = true;
                brace_depth += 1;
            }
            Some(PunctuationKind::RightBrace) => {
                brace_depth = brace_depth.saturating_sub(1);
            }
            Some(PunctuationKind::EqualEqual) => {
                saw_equal_equal = true;
            }
            Some(PunctuationKind::Arrow) if (paren_depth | bracket_depth | brace_depth) == 0 => {
                let Some(next) = tokens.find(|token| !token.is_trivia()) else {
                    return Ok(());
                };
                if next.punctuation() != Some(PunctuationKind::LeftBrace) {
                    return Ok(());
                }
                if saw_equal_equal {
                    return Err(input.error_here(
                        "outcome-specific ensures rejects Boolean guards; write the exact declared result case as `Result::Case -> { guarantees }`",
                    ));
                }
                if saw_group_open {
                    return Err(input.error_here(
                        "outcome-specific `ensures` does not accept case literals; write the exact path `Result::Case -> { guarantees }`",
                    ));
                }
                return Err(input.error_here(
                    "outcome-specific `ensures` requires the exact result-case path `Result::Case -> { guarantees }`",
                ));
            }
            _ => {
                if matches!(
                    token.kind,
                    tokens::TokenKind::Identifier | tokens::TokenKind::Keyword(_)
                ) && matches!(
                    input.spelling(token),
                    "requires"
                        | "ensures"
                        | "crashes"
                        | "terminates"
                        | "decreases"
                        | "reaches"
                        | "effects"
                        | "invokes"
                        | "suspends"
                        | "blocks"
                        | "satisfies"
                        | "stack"
                        | "verbatim"
                ) {
                    return Ok(());
                }
            }
        }
    }
    Ok(())
}

fn parse_outcome_specific_ensures_group<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    keyword_source_span: Option<source_text::SourceSpan>,
) -> ParseResult<'tokens, 'source, (Vec<CapabilityContract>, String)> {
    let (result_case, rest) = parse_path_handle_span(input, |member| {
        syntax_trees.items.append_identifier_path_member(member)
    })?;
    let group_name = syntax_trees
        .items
        .identifier_path_members(result_case)
        .iter()
        .map(|member| member.as_str(syntax_trees))
        .collect::<Vec<_>>()
        .join("::");
    let mut input = rest.take_punctuation(PunctuationKind::Arrow, "->")?;
    input = input.take_punctuation(PunctuationKind::LeftBrace, "{")?;
    let mut contracts = Vec::new();

    while !input.at_punctuation(PunctuationKind::RightBrace) {
        let row_input = input;
        let (binding, fact_input) = input.take_optional_label()?;
        let (facts, rest) =
            crate::contracts::facts::parse_proof_facts_until(syntax_trees, fact_input, |input| {
                input.at_punctuation(PunctuationKind::Semicolon)
                    || input.at_punctuation(PunctuationKind::RightBrace)
                    || input.is_empty()
            })?;
        if facts.count() != 1 {
            return Err(row_input.error_here(
                "each outcome-specific ensures row must contain exactly one guarantee",
            ));
        }
        contracts.push(CapabilityContract {
            kind: CapabilityContractKind::EnsuresForResultCase { result_case },
            keyword_source_span,
            binding,
            facts,
        });
        input = rest;
        if input.at_punctuation(PunctuationKind::Semicolon) {
            input = input.take_punctuation(PunctuationKind::Semicolon, ";")?;
        } else if !input.at_punctuation(PunctuationKind::RightBrace) {
            return Err(input.error_here("expected `;` or `}` after outcome-specific ensures row"));
        }
    }
    input = input.take_punctuation(PunctuationKind::RightBrace, "}")?;
    if contracts.is_empty() {
        return Err(input
            .error_here("an outcome-specific ensures group must contain at least one guarantee"));
    }
    Ok(((contracts, group_name), input))
}

fn machine_reaches_clause_boundary(input: Input<'_, '_>) -> bool {
    input.at_punctuation(PunctuationKind::LeftBrace)
        || input.at_punctuation(PunctuationKind::Semicolon)
        || input.at_contextual("requires")
        || input.at_contextual("ensures")
        || input.at_contract_continuation_keyword()
        || input.at_contextual("satisfies")
        || input.at_same_stack_demand()
        || (input.at_contextual("verbatim") && !input.clause_word_is_an_operand())
}

fn parse_crash_header<'tokens, 'source>(
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, (CrashCause, language_core::OperationalModality)> {
    let input = input.take_contextual("crashes")?;
    let (modality, input) = crate::contracts::effects::operational_modality(input)?;
    if input.at_contextual("none") {
        return Err(input.error_here_with_kind(
            diagnostics::ParseRefusalKind::RetiredSyntax,
            "`crashes none` is retired: omitting `crashes?` uniformly promises no crash routes",
        ));
    }
    let (cause, after_cause) = input.take_identifier()?;
    let cause = crate::contracts::effects::parse_crash_cause(&cause, after_cause)?;
    Ok(((cause, modality), after_cause))
}

fn starts_parenthesized_subject_tuple(input: Input<'_, '_>) -> bool {
    use tokens::CompactTokenKind;
    const LEFT_PAREN: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftParen);
    const RIGHT_PAREN: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::RightParen);
    const LEFT_BRACKET: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftBracket);
    const RIGHT_BRACKET: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::RightBracket);
    const LEFT_BRACE: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftBrace);
    const RIGHT_BRACE: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::RightBrace);
    const COMMA: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Comma);

    let kinds = input.compact_kinds();
    if kinds.first().copied() != Some(LEFT_PAREN) {
        return false;
    }

    let mut paren_depth: usize = 1;
    let mut bracket_depth: usize = 0;
    let mut brace_depth: usize = 0;
    let mut saw_inner_token = false;

    for &kind in &kinds[1..] {
        if CompactTokenKind(kind).is_trivia() {
            continue;
        }
        match kind {
            LEFT_PAREN => {
                saw_inner_token = true;
                paren_depth += 1;
            }
            RIGHT_PAREN => {
                paren_depth -= 1;
                if paren_depth == 0 {
                    return !saw_inner_token;
                }
            }
            LEFT_BRACKET => {
                saw_inner_token = true;
                bracket_depth += 1;
            }
            RIGHT_BRACKET => {
                saw_inner_token = true;
                bracket_depth = bracket_depth.saturating_sub(1);
            }
            LEFT_BRACE => {
                saw_inner_token = true;
                brace_depth += 1;
            }
            RIGHT_BRACE => {
                saw_inner_token = true;
                brace_depth = brace_depth.saturating_sub(1);
            }
            COMMA if paren_depth == 1 && bracket_depth == 0 && brace_depth == 0 => {
                return true;
            }
            _ => {
                saw_inner_token = true;
            }
        }
    }

    false
}

fn parse_ranked_subjects<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, RankedSubjects> {
    let kind = if starts_parenthesized_subject_tuple(input) {
        ListKind::Tuple
    } else {
        ListKind::Subject
    };
    let (ranking_subjects, mut rest) = parse_expression_list(syntax_trees, input, kind)?;
    let mut ranking_view = HandleSpan::empty();
    let mut ranking_view_arguments = HandleSpan::empty();

    if rest.at_punctuation(PunctuationKind::Arrow) {
        rest = rest.take_punctuation(PunctuationKind::Arrow, "->")?;
        let (order, next) = parse_path_handle_span(rest, |member| {
            syntax_trees.items.append_identifier_path_member(member)
        })?;
        ranking_view = order;
        rest = next;

        if rest.at_punctuation(PunctuationKind::LeftParen) {
            (ranking_view_arguments, rest) =
                parse_expression_list(syntax_trees, rest, ListKind::Tuple)?;
        }
    }

    let mut ranking_range = syntax_trees::expression::ExpressionHandle::invalid();
    if rest.at_contextual("in") {
        let range_input = rest.take_contextual("in")?;
        let (start, after_start) = parse_expression_handle_without_struct_literals_or_membership(
            syntax_trees,
            range_input,
        )?;
        let end_inclusive = if after_start.at_punctuation(PunctuationKind::DotDotEqual) {
            true
        } else if after_start.at_punctuation(PunctuationKind::DotDot) {
            false
        } else {
            return Err(after_start.expected_one_of_here(&["`..`", "`..=`"]));
        };
        let after_separator = if end_inclusive {
            after_start.take_punctuation(PunctuationKind::DotDotEqual, "..=")?
        } else {
            after_start.take_punctuation(PunctuationKind::DotDot, "..")?
        };
        let (end, next) = parse_expression_handle_without_struct_literals_or_membership(
            syntax_trees,
            after_separator,
        )?;
        ranking_range =
            syntax_trees
                .expressions
                .insert(ExpressionNode::Range(TableRangeExpression {
                    start,
                    end,
                    end_inclusive,
                }));
        rest = next;
    }

    Ok((
        (
            ranking_subjects,
            ranking_view,
            ranking_view_arguments,
            ranking_range,
        ),
        rest,
    ))
}
