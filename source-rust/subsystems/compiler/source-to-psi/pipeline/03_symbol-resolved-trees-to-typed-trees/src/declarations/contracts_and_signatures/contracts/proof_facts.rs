pub(crate) mod domain_selections;
use crate::types::type_reference::lower_type_reference_into_table;
pub(crate) use domain_selections::normalize as normalize_membership_selections;

use crate::expressions::expression::{
    lower_expression_handle_from_table_with_symbol_substitution, lower_fact_expression,
};
use crate::expressions::proposition::is_proposition_call_target;
use crate::lowerer::Lowerer;
use crate::lowerer::name::lower_name;
use crate::source_resolved as resolved;
use crate::source_state as typed;
use crate::source_symbols::JoinedPath;
use crate::tables::resolved_expressions;
use crate::types::type_reference::domain_aliases::expand_domain_reference;
use arena::HandleSpan;
use diagnostics::{Diagnostic, TypingRefusalKind};

pub(crate) fn lower_proof_facts(
    lowerer: &mut Lowerer,
    facts: HandleSpan<resolved::domain::ProofFact>,
) -> Result<HandleSpan<typed::domain::ProofFact>, Diagnostic> {
    let mut lowered = HandleSpan::empty();

    for (offset, fact) in lowerer.source_trees.proof_facts(facts).iter().enumerate() {
        let source_fact =
            facts.handle_at(u32::try_from(offset).expect("proof fact offset overflow"));
        let source_span = lowerer.source_trees.proof_fact_source_span(source_fact);
        match fact {
            resolved::domain::ProofFact::Expression(expression) => {
                let fact = lower_expression_fact(lowerer, *expression)?;
                let handle = lowerer
                    .typed_trees
                    .proof_facts
                    .append_to_span(&mut lowered, fact);
                if let Some(source_span) = source_span {
                    lowerer
                        .typed_trees
                        .set_proof_fact_source_span(handle, source_span);
                }
            }
            resolved::domain::ProofFact::Membership(membership) => {
                let value = lower_expression_handle_from_table_with_symbol_substitution(
                    Some(lowerer.source_trees),
                    &lowerer.source_trees.tables.bodies.expressions,
                    &mut lowerer.typed_trees,
                    membership.value,
                    None,
                )?;
                let authored_path = lowerer
                    .source_trees
                    .domain_path_members(membership.domain)
                    .to_vec();
                let domain_arguments =
                    lower_membership_domain_arguments(lowerer, membership, source_span)?;
                let expanded = expand_domain_reference(
                    lowerer.source_trees,
                    &lowerer.typed_trees,
                    membership.domain_symbol,
                    authored_path,
                )?;
                if !domain_arguments.is_empty() && expanded.len() != 1 {
                    let alias = lowerer
                        .source_trees
                        .domain_path_members(membership.domain)
                        .joined_path();
                    return Err(with_optional_source_span(
                        Diagnostic::error(format!(
                            "domain alias `{alias}` does not take index arguments"
                        ))
                        .with_refusal_kind(TypingRefusalKind::DomainIndexArityMismatch),
                        source_span,
                    ));
                }
                for atom in expanded {
                    let mut domain = HandleSpan::empty();
                    for member in atom.path {
                        lowerer
                            .typed_trees
                            .domain_path_members
                            .append_to_span(&mut domain, lower_name(&member));
                    }
                    let (semantic_domain, domain_arguments) = match atom.application {
                        Some((identity, indices)) => (
                            identity,
                            lowerer
                                .typed_trees
                                .type_reference_table
                                .insert_type_reference_handles(indices),
                        ),
                        None => (
                            semantic_vocabulary::SemanticDomainId::NULL,
                            domain_arguments,
                        ),
                    };
                    let handle = lowerer.typed_trees.proof_facts.append_to_span(
                        &mut lowered,
                        typed::domain::ProofFact::Membership(typed::domain::ProofMembershipFact {
                            value,
                            domain,
                            domain_symbol: atom.symbol,
                            domain_arguments,
                            semantic_domain,
                            authored_domain_selection: membership.authored_domain_selection,
                        }),
                    );
                    if let Some(source_span) = source_span {
                        lowerer
                            .typed_trees
                            .set_proof_fact_source_span(handle, source_span);
                    }
                }
            }
        }
    }

    Ok(lowered)
}

fn with_optional_source_span(
    diagnostic: Diagnostic,
    source_span: Option<source_text::SourceSpan>,
) -> Diagnostic {
    match diagnostic.source_span.or(source_span) {
        Some(source_span) => diagnostic.with_source_span(source_span),
        None => diagnostic,
    }
}

fn lower_membership_domain_arguments(
    lowerer: &mut Lowerer,
    membership: &resolved::domain::ProofMembershipFact,
    source_span: Option<source_text::SourceSpan>,
) -> Result<HandleSpan<typed::types::TypeReferenceHandle>, Diagnostic> {
    if membership.domain_arguments.is_empty() {
        return Ok(HandleSpan::empty());
    }
    let source_arguments = lowerer
        .source_trees
        .child_type_references(membership.domain_arguments)
        .to_vec();
    let mut arguments = Vec::with_capacity(source_arguments.len());
    for argument in &source_arguments {
        arguments.push(lower_type_reference_into_table(lowerer, argument)?);
    }
    if let Some(domain) = lowerer
        .typed_trees
        .domain_definition(membership.domain_symbol)
    {
        check_membership_argument_count(&lowerer.typed_trees, domain, arguments.len())
            .map_err(|diagnostic| with_optional_source_span(diagnostic, source_span))?;
    }
    Ok(lowerer
        .typed_trees
        .type_reference_table
        .insert_type_reference_handles(arguments))
}

fn check_membership_argument_count(
    program: &typed::TypedTrees,
    domain: &typed::domain::DomainDefinition,
    supplied: usize,
) -> Result<(), Diagnostic> {
    let index_parameters = typed::domain::index_parameters(program, domain);
    if supplied != index_parameters.len() {
        return Err(Diagnostic::error(format!(
            "domain family `{}` requires {} closed index argument(s), but {} were supplied",
            domain.name,
            index_parameters.len(),
            supplied
        ))
        .with_refusal_kind(TypingRefusalKind::DomainIndexArityMismatch));
    }
    Ok(())
}

/// Membership on a reference names the domains of its referent.
/// Keep the complete nominal carrier; neither field layout nor a
/// receiving domain may replace the actual operand's declared type.
fn membership_carrier_type(
    program: &typed::TypedTrees,
    reference: typed::types::TypeReferenceHandle,
) -> Option<typed::types::TypeReferenceHandle> {
    let types = &program.type_reference_table;
    if !types.contains_type_reference(reference) {
        return None;
    }
    let carrier = types.unconstrained_type_reference(reference);
    let carrier = match types.type_reference(carrier) {
        typed::types::TypeReferenceNode::Reference { referee, .. } => {
            if !types.contains_type_reference(*referee) {
                return None;
            }
            *referee
        }
        _ => reference,
    };
    types.contains_type_reference(carrier).then_some(carrier)
}

pub(crate) fn has_pending_memberships_from(
    program: &typed::TypedTrees,
    proof_fact_frontier: usize,
) -> bool {
    program
        .proof_facts
        .iter_from(proof_fact_frontier)
        .any(|(_, fact)| {
            let Some(membership) = fact.as_membership() else {
                return false;
            };
            if !membership.domain_symbol.is_valid() {
                return membership.authored_domain_selection.is_some();
            }
            program
                .domain_arguments_for_instance(membership.domain_symbol, membership.semantic_domain)
                .is_none()
        })
}

pub(crate) fn intern_proof_membership_instances(
    program: &mut typed::TypedTrees,
    owners: &mut crate::expressions::operand_owners::CohortOperandOwners,
    proof_fact_frontier: usize,
    include: impl Fn(arena::Handle<typed::domain::ProofFact>) -> bool,
) -> Result<(), Diagnostic> {
    let mut types = crate::types::typing_queries::DeclaredExpressionTypes::default();
    let mut instances = Vec::new();
    for (handle, fact) in program
        .proof_facts
        .iter_from(proof_fact_frontier)
        .filter(|(handle, _)| include(*handle))
    {
        let Some(membership) = fact.as_membership() else {
            continue;
        };
        if !membership.domain_symbol.is_valid() {
            continue;
        }
        if program
            .domain_arguments_for_instance(membership.domain_symbol, membership.semantic_domain)
            .is_some()
        {
            continue;
        }
        let Some(domain) = program.domain_definition(membership.domain_symbol) else {
            continue;
        };
        let source_span = program.proof_fact_source_span(handle);
        check_membership_argument_count(program, domain, membership.domain_arguments.len())
            .map_err(|diagnostic| with_optional_source_span(diagnostic, source_span))?;
        let alias = membership
            .authored_domain_selection
            .and_then(|occurrence| program.authored_declaration_selections().get(occurrence))
            .and_then(|selection| match selection.target() {
                crate::declaration_selection::AuthoredDeclarationSelectionTarget::Resolved(
                    selected,
                ) => program.domain_definition(selected.selected_symbol()),
                _ => None,
            })
            .filter(|written| written.alias.is_some() && written.type_parameters.is_empty());
        if let Some(alias) = alias {
            // The fact names one expanded leaf. Its carrier comes from
            // the written alias, including when the candidate's own
            // carrier is different. The ordinary membership check compares them.
            let identity = typed::domain::expanded_alias_members(program, alias.symbol)
                .ok()
                .and_then(|leaves| {
                    leaves.into_iter().find(|(leaf, identity)| {
                        leaf.symbol == domain.symbol
                            && (!membership.semantic_domain.is_valid()
                                || *identity == membership.semantic_domain)
                    })
                })
                .map(|(_, identity)| identity)
                .unwrap_or_default();
            instances.push((
                handle,
                domain.symbol,
                None,
                membership.domain_arguments,
                identity,
            ));
            continue;
        }
        if program.domain_type_parameters(domain).is_empty() {
            instances.push((
                handle,
                membership.domain_symbol,
                None,
                membership.domain_arguments,
                domain.semantic_id,
            ));
            continue;
        }
        let arguments = membership.domain_arguments;
        let mut carrier = None;
        let mut missing = false;
        let holders = owners
            .expression_owners(membership.value)
            .collect::<Vec<_>>();
        for owner in &holders {
            let Some(found) = types
                .get(program, *owner, membership.value)
                .and_then(|reference| membership_carrier_type(program, reference))
                .map(|reference| {
                    program
                        .type_reference_table
                        .unconstrained_type_reference(reference)
                })
            else {
                missing = true;
                continue;
            };
            if carrier.is_some_and(|earlier| {
                program.package_qualified_type_identity(earlier)
                    != program.package_qualified_type_identity(found)
            }) {
                return Err(with_optional_source_span(
                    Diagnostic::error(
                        "domain membership has conflicting declared carrier contexts",
                    )
                    .with_refusal_kind(TypingRefusalKind::DomainMembershipInvalid),
                    source_span,
                ));
            }
            carrier = Some(found);
        }
        if missing || carrier.is_none() {
            // A missing receiving type is pending work on its actual
            // declaration, not permission to guess the family's carrier.
            instances.push((
                handle,
                membership.domain_symbol,
                None,
                arguments,
                semantic_vocabulary::SemanticDomainId::NULL,
            ));
        } else {
            instances.push((
                handle,
                membership.domain_symbol,
                carrier,
                arguments,
                semantic_vocabulary::SemanticDomainId::NULL,
            ));
        }
    }
    let mut updated_facts = Vec::new();
    for (handle, declaration, carrier, arguments, original) in instances {
        let (semantic_domain, supplied) = if let Some(carrier) = carrier {
            crate::types::type_reference::selected_domain_application(
                program,
                declaration,
                carrier,
                arguments,
            )
            .map_err(|diagnostic| {
                with_optional_source_span(diagnostic, program.proof_fact_source_span(handle))
            })?
        } else if original.is_valid() {
            (original, arguments)
        } else {
            let typed::domain::ProofFact::Membership(membership) = program.proof_facts.get(handle)
            else {
                return Err(Diagnostic::error("domain membership changed its fact kind")
                    .with_refusal_kind(TypingRefusalKind::DomainMembershipInvalid));
            };
            let holders = owners
                .expression_owners(membership.value)
                .collect::<Vec<_>>();
            let source_span = program.proof_fact_source_span(handle).unwrap_or_default();
            if holders.is_empty() {
                return Err(with_optional_source_span(
                    Diagnostic::error(
                        "no product route yet: domain membership has no declared carrier owner",
                    )
                    .with_refusal_kind(TypingRefusalKind::DomainMembershipInvalid),
                    Some(source_span),
                ));
            }
            for owner in holders {
                program.record_deferred_refusal(
                    owner,
                    typed::deferred_refusals::DeferredRequest::ContractMembershipSelection,
                    source_span,
                );
            }
            continue;
        };
        if let typed::domain::ProofFact::Membership(membership) =
            program.proof_facts.get_mut(handle)
        {
            let value = membership.value;
            membership.semantic_domain = semantic_domain;
            membership.domain_arguments = supplied;
            if supplied != arguments {
                updated_facts.push((value, handle));
            }
        }
    }
    for (value, handle) in updated_facts {
        owners.propagate_proof_fact_for_value(program, value, program.proof_facts.get(handle));
    }
    owners.sync_applications(program);
    Ok(())
}

pub(crate) fn lower_contract_kind(
    kind: &resolved::signature::SignatureContractKind,
) -> typed::signature::SignatureContractKind {
    match kind {
        resolved::signature::SignatureContractKind::Requires => {
            typed::signature::SignatureContractKind::Requires
        }
        resolved::signature::SignatureContractKind::Ensures => {
            typed::signature::SignatureContractKind::Ensures
        }
        resolved::signature::SignatureContractKind::EnsuresForResultCase {
            result_data,
            result_case,
        } => typed::signature::SignatureContractKind::EnsuresForResultCase {
            result_data: *result_data,
            result_case: *result_case,
        },
        resolved::signature::SignatureContractKind::Crashes { cause, modality } => {
            typed::signature::SignatureContractKind::Crashes {
                cause: match cause {
                    resolved::signature::CrashCause::Trap => typed::signature::CrashCause::Trap,
                    resolved::signature::CrashCause::Abort => typed::signature::CrashCause::Abort,
                },
                modality: *modality,
            }
        }
    }
}

pub(crate) fn lower_signature_contract(
    lowerer: &mut Lowerer,
    contract: &resolved::signature::SignatureContract,
) -> Result<typed::signature::SignatureContract, Diagnostic> {
    // Every callable contract admits total policy arithmetic, including
    // requirements without a body. The declaration kind is irrelevant.
    let facts = lowerer.admitting_contract_policy_operators(|lowerer| {
        lower_proof_facts(lowerer, contract.facts)
    })?;
    Ok(typed::signature::SignatureContract {
        kind: lower_contract_kind(&contract.kind),
        keyword_source_span: contract.keyword_source_span,
        binding: contract
            .binding
            .as_ref()
            .map(crate::lowerer::name::lower_name),
        facts,
    })
}

pub(crate) fn lower_expression_fact(
    lowerer: &mut Lowerer,
    expression: resolved::expression::ExpressionHandle,
) -> Result<typed::domain::ProofFact, Diagnostic> {
    if let resolved::expression::ExpressionNode::Call(call) =
        resolved_expressions(lowerer.source_trees).expression(expression)
        && is_proposition_call_target(&lowerer.source_trees.symbols, call.target_symbol)
    {
        return crate::expressions::proposition::lower_proposition_application(lowerer, call)
            .map(typed::domain::ProofFact::Proposition);
    }
    lower_fact_expression(lowerer, expression).map(typed::domain::ProofFact::Expression)
}
pub(crate) fn lower_statement_fact(
    lowerer: &mut Lowerer,
    expression: resolved::expression::ExpressionHandle,
) -> Result<arena::Handle<typed::domain::ProofFact>, Diagnostic> {
    let span = resolved_expressions(lowerer.source_trees).source_span(expression);
    let fact = lower_expression_fact(lowerer, expression)?;
    let handle = lowerer.typed_trees.proof_facts.insert(fact);
    lowerer.typed_trees.set_proof_fact_source_span(handle, span);
    Ok(handle)
}
