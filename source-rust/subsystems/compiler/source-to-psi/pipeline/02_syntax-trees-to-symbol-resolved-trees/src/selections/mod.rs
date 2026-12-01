/*
    Exact declaration selection that lexical lookup alone cannot settle.

    The resolver runs these in a fixed order. Operator homes are selected
    before symbol assignment; the rest run once every declaration has a
    symbol: the authored-selection ledger, nominal machine-parameter
    requirements, closed conformance rows, domain establishment routes,
    evidence forwardings, and service reaches. `signature_free_requirements` is the shared law for paths
    that name a trait requirement without a call signature.
*/

pub(crate) mod authored_selections;
pub(crate) mod body_calls;
pub(crate) mod call_identity;
pub(crate) mod callable_inference;
pub(crate) mod conformance_blocks;
pub(crate) mod domain_establishment;
#[cfg(test)]
mod domain_exposure_tests;
pub(crate) mod domain_operator_homes;
pub(crate) mod evidence_forwardings;

pub(crate) mod machine_parameter_requirements;
pub(crate) mod machine_token_bindings;
pub(crate) mod service_reaches;
pub(crate) mod signature_free_requirements;
mod static_arguments;

use crate::lowering::lowerer::Lowerer;
use crate::source_symbols::JoinedPath;
use diagnostics::Diagnostic;

/*
    The kinds a top-level source name may resolve to — the lookup list
    selection checks share when they accept any visible declaration.
*/
pub(crate) const ANY_DECLARATION_LOOKUP_KINDS: &[symbols::SymbolKind] = &[
    symbols::SymbolKind::Module,
    symbols::SymbolKind::BuiltinType,
    symbols::SymbolKind::BuiltinFunction,
    symbols::SymbolKind::Data,
    symbols::SymbolKind::Domain,
    symbols::SymbolKind::Machine,
    symbols::SymbolKind::Operator,
    symbols::SymbolKind::Measure,
    symbols::SymbolKind::Proposition,
    symbols::SymbolKind::MathematicalDefinition,
    symbols::SymbolKind::Trait,
    symbols::SymbolKind::Conformance,
    symbols::SymbolKind::Const,
    symbols::SymbolKind::ConformanceParameter,
    symbols::SymbolKind::WireSchema,
];

/*
    Move every top-level operator into its exact domain's operator family.
    Runs before symbol assignment.
*/
pub(crate) fn select_operator_homes(lowerer: &mut Lowerer) -> Result<(), Vec<Diagnostic>> {
    let selection = lowerer.constant_selection.as_ref().ok_or_else(|| {
        vec![
            Diagnostic::error("operator homes lost the prepared declaration selector")
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect),
        ]
    })?;
    domain_operator_homes::normalize_domain_operator_homes(
        &mut lowerer.symbol_resolved_trees,
        selection,
    )
    .map_err(|diagnostic| vec![diagnostic])?;
    Ok(())
}

/*
    Record the authored-selection ledger: one exact occurrence per authored
    source token, after constants have been substituted.
*/
pub(crate) fn finalize_authored_selections(lowerer: &mut Lowerer) -> Result<(), Vec<Diagnostic>> {
    let const_roots = lowerer
        .pending_const_declarations
        .iter()
        .map(|pending| {
            lowerer
                .symbol_resolved_trees
                .const_declarations
                .get(pending.declaration)
        })
        .flat_map(|declaration| [declaration.initializer, declaration.authored_initializer])
        .filter(|expression| expression.is_valid())
        .collect::<Vec<_>>();
    if !const_roots.is_empty() {
        bind_named_implementation_const_calls(&mut lowerer.symbol_resolved_trees, &const_roots)
            .map_err(|message| {
                vec![
                    Diagnostic::error(message).with_refusal_kind(
                        diagnostics::ResolutionRefusalKind::ConstantCustodyInvalid,
                    ),
                ]
            })?;
    }
    authored_selections::normalize_case_membership_facts(
        &mut lowerer.symbol_resolved_trees,
        &lowerer.pending_authored_proof_memberships,
    )
    .map_err(|diagnostic| vec![diagnostic])?;
    let first_roots = lowerer.seed_roots();
    let first_storage = lowerer.seed_storage();
    let seeded_completed = lowerer
        .seed
        .is_some()
        .then(|| crate::resolver::SelectedMachines::new(&lowerer.completed_machines));
    let expression_work = lowerer
        .symbol_resolved_trees
        .tables
        .bodies
        .expressions
        .iter_expressions_from(first_storage.expressions)
        .map(|(expression, _)| expression)
        .collect::<Vec<_>>();
    if !expression_work.is_empty() {
        conformance_blocks::bind_named_implementation_values(
            &mut lowerer.symbol_resolved_trees,
            &expression_work,
        )
        .map_err(|diagnostic| vec![diagnostic])?;
        signature_free_requirements::bind_reflected_requirement_paths(
            &mut lowerer.symbol_resolved_trees,
            &expression_work,
        )
        .map_err(|diagnostic| vec![diagnostic])?;
        signature_free_requirements::bind_requirement_binding_expressions(
            &mut lowerer.symbol_resolved_trees,
            &expression_work,
        )
        .map_err(|diagnostic| vec![diagnostic])?;
    }
    authored_selections::finalize_authored_expression_selections(
        &mut lowerer.symbol_resolved_trees,
        &expression_work,
        &lowerer.pending_authored_expressions,
        &lowerer.pending_authored_proof_memberships,
        &lowerer.projected_alias_calls,
        first_roots,
        first_storage.signature_contracts,
        seeded_completed.as_ref(),
    )
    .map_err(|diagnostic| vec![diagnostic])?;
    Ok(())
}

/*
    Settle every remaining selection once the ledger exists: signature-free
    compatibility, machine-parameter requirements, evidence forwardings,
    closed conformance rows and their reference selections, establishment
    routes and service reaches. Resolution then normalizes the selected table
    work and routes conformance member requirement calls over those tables.
*/
pub(crate) fn finalize(lowerer: &mut Lowerer) -> Result<(), Vec<Diagnostic>> {
    let pure_body = lowerer.is_pure_body_completion();
    let first_roots = lowerer.seed_roots();
    let first_storage = lowerer.seed_storage();
    let compatibility = validate_signature_free_requirement_compatibility(
        &lowerer.symbol_resolved_trees,
        first_storage.data_type_parameters,
        first_roots.domain_definitions,
    );
    if !compatibility.is_empty() {
        return Err(compatibility);
    }
    normalize_nominal_machine_parameter_requirements(
        &mut lowerer.symbol_resolved_trees,
        first_storage.data_type_parameters,
        pure_body,
    )?;
    normalize_trait_machine_requirement_arguments(
        &mut lowerer.symbol_resolved_trees,
        first_roots.conformances,
    )
    .map_err(|diagnostic| vec![diagnostic])?;
    evidence_forwardings::bind_evidence_forwarding_owners(
        &mut lowerer.symbol_resolved_trees,
        first_storage.evidence_forwardings,
    );
    let machine_ordinals = if pure_body {
        (0..lowerer.symbol_resolved_trees.machines.len())
            .map(Some)
            .collect()
    } else {
        conformance_blocks::normalize_closed_conformance_blocks(&mut lowerer.symbol_resolved_trees)
            .map_err(|diagnostic| vec![diagnostic])?
    };
    static_arguments::bind(
        &mut lowerer.symbol_resolved_trees,
        first_storage,
        first_roots,
    )
    .map_err(|diagnostic| vec![diagnostic])?;
    if !pure_body {
        lowerer.declaration_scopes = None;
        lowerer.pending_machine_bodies.retain_mut(|pending| {
            match machine_ordinals
                .get(pending.machine_ordinal)
                .copied()
                .flatten()
            {
                Some(ordinal) => {
                    pending.machine_ordinal = ordinal;
                    true
                }
                None => false,
            }
        });
    }
    finalize_conformance_reference_selections(
        &mut lowerer.symbol_resolved_trees,
        first_roots.conformances,
    )
    .map_err(|diagnostic| vec![diagnostic])?;
    let seeded = lowerer.seed.is_some();
    domain_establishment::normalize_domain_establishment_routes(
        &mut lowerer.symbol_resolved_trees,
        first_roots.domain_definitions,
    )
    .map_err(|diagnostic| vec![diagnostic])?;
    service_reaches::normalize_service_reaches(
        &mut lowerer.symbol_resolved_trees,
        &machine_ordinals,
        &lowerer.pending_machine_service_reaches,
        &lowerer.pending_signature_service_reaches,
        seeded,
        first_roots,
        first_storage,
    )
    .map_err(|diagnostic| vec![diagnostic])?;
    crate::names::bind_service_application_arguments(
        &mut lowerer.symbol_resolved_trees,
        first_storage.service_reach_definitions,
        first_roots.traits,
    )?;
    Ok(())
}

/*
    The authored-nominal machine contract beneath a type parameter, when it
    carries one, with its `::`-rendered requirement path.
*/
pub(super) fn authored_nominal_requirement(
    parameter: &crate::source_resolved::data::TypeParameter,
) -> Option<(
    &Vec<crate::source_resolved::name::DiagnosticName>,
    &arena::HandleSpan<crate::source_resolved::types::TypeReference>,
    String,
)> {
    let crate::source_resolved::data::TypeParameterKind::Machine {
        contract:
            crate::source_resolved::data::MachineParameterContract::AuthoredNominal {
                requirement,
                trait_arguments,
            },
    } = &parameter.kind
    else {
        return None;
    };
    let rendered = requirement.joined_path();
    Some((requirement, trait_arguments, rendered))
}

/*
    The `TypeReference` carriers that cannot hold a member or collection —
    the no-op tail several selection walks repeat verbatim.
*/
macro_rules! leaf_carrier_type_reference_pattern {
    () => {
        crate::source_resolved::types::TypeReference::FixedArray(_)
            | crate::source_resolved::types::TypeReference::Slice(_)
            | crate::source_resolved::types::TypeReference::Generic(_)
            | crate::source_resolved::types::TypeReference::ConstExpression(_)
            | crate::source_resolved::types::TypeReference::Callable { .. }
            | crate::source_resolved::types::TypeReference::Named { .. }
            | crate::source_resolved::types::TypeReference::Unit
    };
}
use crate::constants::initializer_dependencies::bind_named_implementation_const_calls;
use authored_selections::finalize_conformance_reference_selections;
pub(super) use leaf_carrier_type_reference_pattern;
use machine_parameter_requirements::normalize_nominal_machine_parameter_requirements;
use machine_parameter_requirements::normalize_trait_machine_requirement_arguments;
use signature_free_requirements::validate_signature_free_requirement_compatibility;

#[cfg(test)]
mod runtime_callable_reach_tests;
