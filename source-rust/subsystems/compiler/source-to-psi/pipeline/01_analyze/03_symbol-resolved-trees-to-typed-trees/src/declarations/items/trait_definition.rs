use crate::declaration_selection::AuthoredDeclarationSelectionKind;
use crate::lowerer::Lowerer;
use crate::lowerer::name::{lower_name, lower_names};
use crate::signatures::callable_signature::lower_state_signature;
use crate::signatures::type_parameters::lower_type_parameters;
use crate::source_resolved as resolved;
use crate::source_resolved::signature::StateSignature;
use crate::source_state as typed;
use crate::types::type_reference::retain_type_reference_selection;
use arena::HandleSpan;
use diagnostics::{Diagnostic, TypingRefusalKind};
use typed::trait_definition::TraitRefinementClause;

pub(crate) fn lower_trait_definition(
    lowerer: &mut Lowerer,
    trait_definition: &resolved::trait_definition::TraitDefinition,
) -> Result<typed::trait_definition::TraitDefinition, Diagnostic> {
    let mut typed_trait = typed::trait_definition::TraitDefinition {
        symbol: trait_definition.symbol,
        is_boundary: trait_definition.is_boundary,
        is_public: trait_definition.is_public,
        name: lower_name(&trait_definition.name),
        lifetime_parameters: lower_names(&trait_definition.lifetime_parameters),
        type_parameters: HandleSpan::empty(),
        conformance_bounds: Vec::new(),
        requires: HandleSpan::empty(),
        machines: HandleSpan::empty(),
        fields: HandleSpan::empty(),
        predicate_subject_symbol: trait_definition.predicate_subject_symbol,
        requires_facts: HandleSpan::empty(),
        refines: None,
        refinement_clauses: Vec::new(),
    };

    typed_trait.type_parameters = lower_type_parameters(lowerer, trait_definition.type_parameters)?;

    typed_trait.conformance_bounds = crate::signatures::evidence::lower_conformance_bounds(
        lowerer,
        &trait_definition.conformance_bounds,
    )?;

    for requirement in lowerer
        .source_trees
        .trait_requirements(trait_definition.requires)
    {
        retain_type_reference_selection(
            lowerer.source_trees,
            &mut lowerer.typed_trees,
            &requirement.name,
            requirement.symbol,
            lowerer.type_reference_exposure,
            AuthoredDeclarationSelectionKind::TypeReference,
        )?;
        let operands = crate::types::type_reference::lower_trait_arguments(
            lowerer,
            requirement.symbol,
            requirement.arguments,
        )?;
        let arguments = lowerer
            .typed_trees
            .type_reference_table
            .insert_type_reference_handles(operands);
        lowerer.typed_trees.push_trait_requirement(
            &mut typed_trait,
            typed::trait_definition::TraitRequirement {
                symbol: requirement.symbol,
                name: lower_name(&requirement.name),
                lifetime_arguments: lower_names(&requirement.lifetime_arguments),
                arguments,
                source_span: requirement.name.source_span(),
            },
        );
    }

    for signature in lowerer
        .source_trees
        .trait_machine_signatures(trait_definition.machines)
    {
        let signature = lowerer.with_source_owner(signature.symbol, |lowerer| {
            lower_state_signature(lowerer, signature)
        })?;
        lowerer
            .typed_trees
            .push_trait_machine_signature(&mut typed_trait, signature);
    }

    let trait_fields = lowerer
        .source_trees
        .trait_fields(trait_definition.fields)
        .to_vec();
    for field in &trait_fields {
        let lowered = crate::declarations::items::data::lower_data_field(lowerer, field)?;
        lowerer
            .typed_trees
            .push_trait_field(&mut typed_trait, lowered);
    }
    typed_trait.requires_facts =
        crate::contracts::proof_facts::lower_proof_facts(lowerer, trait_definition.requires_facts)?;

    if let Some(base) = &trait_definition.refines {
        let base_definition = lowerer.source_trees.roots.trait_definition(base.symbol);
        let Some(base_definition) = base_definition else {
            return Err(Diagnostic::error(format!(
                "transparent refinement `{}` base `{}` does not name a trait",
                trait_definition.name.as_str(),
                base.name.as_str(),
            ))
            .with_refusal_kind(TypingRefusalKind::InvalidTraitRefinement));
        };
        retain_type_reference_selection(
            lowerer.source_trees,
            &mut lowerer.typed_trees,
            &base.name,
            base.symbol,
            lowerer.type_reference_exposure,
            AuthoredDeclarationSelectionKind::TypeReference,
        )?;
        let operands = crate::types::type_reference::lower_trait_arguments(
            lowerer,
            base.symbol,
            base.arguments,
        )?;
        let base_arguments = lowerer
            .typed_trees
            .type_reference_table
            .insert_type_reference_handles(operands);
        typed_trait.refines = Some(typed::trait_definition::TraitRequirement {
            symbol: base.symbol,
            name: lower_name(&base.name),
            lifetime_arguments: lower_names(&base.lifetime_arguments),
            arguments: base_arguments,
            source_span: base.name.source_span(),
        });
        let base_machines = lowerer
            .source_trees
            .trait_machine_signatures(base_definition.machines)
            .to_vec();
        let mut seen_named = std::collections::HashSet::<_, arena::BuildIndexHasher>::default();
        for clause in &trait_definition.refinement_clauses {
            let signature = lowerer.with_source_owner(clause.signature.symbol, |lowerer| {
                lower_state_signature(lowerer, &clause.signature)
            })?;
            let covered: Vec<&StateSignature> = match &clause.requirement {
                Some(requirement) => {
                    let matching = base_machines
                        .iter()
                        .filter(|machine| machine.name == *requirement)
                        .collect::<Vec<_>>();
                    if matching.is_empty() {
                        return Err(Diagnostic::error(format!(
                            "refinement clause `machine {}::{}` names no requirement of base trait `{}`",
                            base.name.as_str(),
                            requirement.as_str(),
                            base.name.as_str(),
                        ))
                        .with_refusal_kind(TypingRefusalKind::InvalidTraitRefinement));
                    }
                    if matching.len() > 1 {
                        return Err(Diagnostic::error(format!(
                            "refinement clause `machine {}::{}` names {} overloads of base trait `{}`; name one exact requirement",
                            base.name.as_str(),
                            requirement.as_str(),
                            matching.len(),
                            base.name.as_str(),
                        ))
                        .with_refusal_kind(TypingRefusalKind::InvalidTraitRefinement));
                    }
                    if !seen_named.insert(requirement.as_str().to_owned()) {
                        return Err(Diagnostic::error(format!(
                            "duplicate refinement clause for `{}`",
                            requirement.as_str(),
                        ))
                        .with_refusal_kind(TypingRefusalKind::InvalidTraitRefinement));
                    }
                    matching
                }
                None => base_machines.iter().collect(),
            };
            if clause.signature.suspends
                && let Some(machine) = covered.iter().find(|machine| !machine.suspends)
            {
                return Err(Diagnostic::error(format!(
                    "refinement clause asserts `suspends` on `{}`, but base trait `{}` does not declare it — a refinement narrows, it cannot add an axis",
                    machine.name.as_str(),
                    base.name.as_str(),
                ))
                .with_refusal_kind(TypingRefusalKind::InvalidTraitRefinement));
            }
            if clause.signature.blocks
                && let Some(machine) = covered.iter().find(|machine| !machine.blocks)
            {
                return Err(Diagnostic::error(format!(
                    "refinement clause asserts `blocks` on `{}`, but base trait `{}` does not declare it — a refinement narrows, it cannot add an axis",
                    machine.name.as_str(),
                    base.name.as_str(),
                ))
                .with_refusal_kind(TypingRefusalKind::InvalidTraitRefinement));
            }
            if !clause.service_reaches.is_empty()
                && let Some(machine) = covered.iter().find(|machine| {
                    !machine.contract_axes.reaches.is_open()
                        && (machine.service_reach_row
                            == crate::source_tables::ServiceReachRowTable::EMPTY_ROW
                            || machine.service_reach_row
                                == semantic_vocabulary::ServiceReachRowId::default())
                })
            {
                return Err(Diagnostic::error(format!(
                    "refinement clause narrows `reaches` on `{}`, but base trait `{}` declares no reach set to narrow",
                    machine.name.as_str(),
                    base.name.as_str(),
                ))
                .with_refusal_kind(TypingRefusalKind::InvalidTraitRefinement));
            }
            let wildcard = clause
                .service_reaches
                .iter()
                .any(|reach| reach.name.as_str() == "_");
            if wildcard && clause.service_reaches.len() > 1 {
                return Err(Diagnostic::error(
                    "refinement clause `reaches _;` is an independent abstract row and does not combine with named services",
                )
                .with_refusal_kind(TypingRefusalKind::InvalidTraitRefinement));
            }
            let service_reach = if clause.service_reach_keyword_source_spans.is_empty() {
                typed::trait_definition::TraitRefinementReach::Inherited
            } else if wildcard {
                typed::trait_definition::TraitRefinementReach::IndependentBounded(
                    covered
                        .iter()
                        .map(|machine| typed::trait_definition::ClauseAbstractReachRow {
                            requirement: lower_name(&machine.name),
                            row: lowerer
                                .typed_trees
                                .service_reach_rows
                                .intern_abstract(machine.service_reach_row),
                        })
                        .collect(),
                )
            } else {
                typed::trait_definition::TraitRefinementReach::Concrete(
                    clause.signature.service_reach_row,
                )
            };
            typed_trait.refinement_clauses.push(TraitRefinementClause {
                requirement: clause.requirement.as_ref().map(lower_name),
                signature,
                service_reaches: clause
                    .service_reaches
                    .iter()
                    .map(|reference| lower_name(&reference.name))
                    .collect(),
                service_reach,
            });
        }
    }

    Ok(typed_trait)
}
