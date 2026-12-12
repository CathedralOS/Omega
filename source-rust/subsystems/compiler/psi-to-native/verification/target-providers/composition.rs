//! Provider realization inventories, composition validation, folded constants, and service schemas.

use build_providers::plans::ProviderPlan;

use crate::selections::selected_checked_candidates_for;
use crate::synchronous_invocations::{
    ProviderRowInvocationFacts, SynchronousBoundaryTarget, SynchronousEntryIdentity,
    validate_selected_synchronous_composition,
};

/// Derived realization inventory for a checked provider body.
///
/// This is realization evidence kept outside portable requirement interfaces:
/// composition follows `provider_slots` (`ProgramToProvider` calls) to check
/// complete-graph acyclicity and propagates `synchronous_entries` to check
/// reachable `invokes` entry ceilings.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProviderRealizationInventory {
    pub provider_slots: Vec<String>,
    pub synchronous_entries: Vec<SynchronousEntryIdentity>,
}

/// An independently compiled provider module supplying one selected plan.
pub struct IndependentProviderModule<'a> {
    pub plan_digest: build_providers::plans::ProviderPlanDigest,
    pub module: &'a terminal_psi::TerminalModule,
    pub candidates: Vec<(String, semantic_vocabulary::MachineId)>,
    pub outgoing_requirements: Vec<String>,
}

/// Derive a checked provider candidate's realization inventory from its
/// synchronous call closure: every reached `ProgramToProvider` slot and every
/// published synchronous entry reachable within the module.
pub fn derive_provider_realization_inventory(
    module: &terminal_psi::TerminalModule,
    calls: &terminal_semantics::synchronous_calls::SynchronousCallGraph<'_>,
    candidate: semantic_vocabulary::MachineId,
) -> Result<ProviderRealizationInventory, String> {
    let (reached, callback_invocations) = calls.from_root_with_callback_invocations(candidate)?;
    let mut provider_slots = Vec::with_capacity(reached.boundaries.len());
    let mut synchronous_entries = Vec::new();
    for machine in &reached.machines {
        for &service in &machine.contract.published_synchronous_entries {
            synchronous_entries.push(service_entry_identity(module, service)?);
        }
    }
    for service in callback_invocations {
        synchronous_entries.push(service_entry_identity(module, service)?);
    }
    for boundary in reached.boundaries {
        let declaration = module
            .boundary_machine(boundary)
            .ok_or_else(|| "invoked boundary has no canonical declaration".to_owned())?;
        let requirement = module
            .identities
            .text(declaration.identity)
            .filter(|text| !text.is_empty())
            .ok_or_else(|| "invoked boundary has no canonical identity".to_owned())?;
        provider_slots.push(requirement.to_owned());
        for &service in &declaration.published_synchronous_entries {
            synchronous_entries.push(service_entry_identity(module, service)?);
        }
    }
    if provider_slots.len() > 1 {
        provider_slots.sort();
        provider_slots.dedup();
    }
    if synchronous_entries.len() > 1 {
        synchronous_entries.sort();
        synchronous_entries.dedup();
    }
    Ok(ProviderRealizationInventory {
        provider_slots,
        synchronous_entries,
    })
}

fn service_entry_identity(
    module: &terminal_psi::TerminalModule,
    service: semantic_vocabulary::ServiceId,
) -> Result<SynchronousEntryIdentity, String> {
    let declaration = module
        .service(service)
        .ok_or_else(|| "published synchronous entry references an unknown service".to_owned())?;
    let application = module
        .identities
        .text(declaration.identity)
        .filter(|text| !text.is_empty())
        .ok_or_else(|| "published synchronous entry has no canonical identity".to_owned())?;
    let mut matched_declaration = None;
    let mut matched_package = None;
    for schema in &module.interfaces.service_schemas {
        if let Some(receiver) = schema
            .surface
            .receiver_applications
            .iter()
            .find(|receiver| schema.surface.identity_text(receiver.application) == application)
        {
            if receiver.argument_identities.is_empty()
                && receiver.lifetime_argument_identities.is_empty()
            {
                let trait_name = schema.surface.identity_text(receiver.trait_name);
                if !trait_name.is_empty() && trait_name != application {
                    matched_declaration = Some(trait_name.to_owned());
                }
            }
            matched_package = receiver.trait_package_identity;
            break;
        }
        if module.identities.text(schema.application) == Some(application) {
            let unparameterized =
                schema
                    .surface
                    .receiver_applications
                    .first()
                    .is_none_or(|receiver| {
                        receiver.argument_identities.is_empty()
                            && receiver.lifetime_argument_identities.is_empty()
                    });
            if unparameterized {
                let trait_name = schema.surface.identity_text(schema.surface.trait_name);
                if !trait_name.is_empty() && trait_name != application {
                    matched_declaration = Some(trait_name.to_owned());
                }
            }
            matched_package = schema.surface.trait_package_identity;
            break;
        }
    }
    Ok(SynchronousEntryIdentity {
        application: application.to_owned(),
        declaration: matched_declaration,
        package: matched_package,
    })
}

/// Validate complete-graph acyclicity and reachable `invokes` entry-ceiling
/// coverage across every selected provider (both fused and independently
/// compiled component providers).
pub fn validate_provider_composition(
    module: &terminal_psi::TerminalModule,
    selected: &build_providers::selections::SelectedProviderPlanFacts,
    independent: &[IndependentProviderModule<'_>],
) -> Result<(), String> {
    validate_provider_composition_with_analyses(module, selected, independent, None)
}

/// Same as [`validate_provider_composition`], reusing shared [`ModuleAnalyses`]
/// for `module` when supplied so callers avoid rebuilding whole-module callable
/// values.
pub fn validate_provider_composition_with_analyses(
    module: &terminal_psi::TerminalModule,
    selected: &build_providers::selections::SelectedProviderPlanFacts,
    independent: &[IndependentProviderModule<'_>],
    analyses: Option<&terminal_semantics::ModuleAnalyses<'_>>,
) -> Result<(), String> {
    let candidates = if independent.is_empty() {
        selected_checked_candidates_for(selected.plans().iter(), module)?
    } else {
        let independent_digests: Vec<_> =
            independent.iter().map(|entry| entry.plan_digest).collect();
        let fused_plans = selected
            .plans_with_digests()
            .filter(|(_, digest)| !independent_digests.contains(digest))
            .map(|(plan, _)| plan);
        selected_checked_candidates_for(fused_plans, module)?
    };
    let calls = match analyses {
        Some(analyses) if std::ptr::eq(analyses.module(), module) => analyses.calls(),
        _ => terminal_semantics::synchronous_calls::SynchronousCallGraph::new(module, None)?,
    };
    let mut independent_graphs = Vec::with_capacity(independent.len());
    for entry in independent {
        independent_graphs.push(
            terminal_semantics::synchronous_calls::SynchronousCallGraph::new(entry.module, None)?,
        );
    }

    // Index each selected slot by its candidates' requirement text once, so a
    // reached boundary looks up its slots instead of rescanning every candidate.
    let mut requirement_slots = candidates
        .iter()
        .flat_map(|matched| {
            matched.candidates.iter().filter_map(|candidate| {
                let requirement = module.identities.text(candidate.requirement_identity)?;
                Some((requirement, matched.selected))
            })
        })
        .collect::<Vec<_>>();
    for entry in independent {
        if let Some((plan, _)) = selected
            .plans_with_digests()
            .find(|(_, digest)| *digest == entry.plan_digest)
        {
            for (requirement, _) in &entry.candidates {
                requirement_slots.push((requirement.as_str(), plan));
            }
        }
    }
    if requirement_slots.len() > 1 {
        requirement_slots.sort_by_key(|(requirement, _)| *requirement);
        requirement_slots
            .dedup_by(|left, right| left.0 == right.0 && std::ptr::eq(left.1, right.1));
    }

    let resolve_slot = |requirement: &str| -> Result<Option<SynchronousBoundaryTarget>, String> {
        let first = requirement_slots.partition_point(|(text, _)| *text < requirement);
        let mut slot: Option<&ProviderPlan> = None;
        for &(_, plan) in requirement_slots[first..]
            .iter()
            .take_while(|(text, _)| *text == requirement)
        {
            match slot {
                None => slot = Some(plan),
                Some(existing) if std::ptr::eq(existing, plan) => {}
                Some(_) => {
                    return Err(format!(
                        "invoked requirement `{requirement}` has competing selected slots"
                    ));
                }
            }
        }
        if let Some((plan, _)) = selected.selected_requirement_row(requirement) {
            match slot {
                None => slot = Some(plan),
                Some(existing) if std::ptr::eq(existing, plan) => {}
                Some(_) => {
                    return Err(format!(
                        "invoked requirement `{requirement}` has competing selected slots"
                    ));
                }
            }
        }
        Ok(slot.map(|plan| slot_target(selected, plan, requirement)))
    };

    let candidates_by_row: Option<Vec<(usize, usize, usize)>> = if candidates.len() > 8 {
        let mut index: Vec<(usize, usize, usize)> = candidates
            .iter()
            .enumerate()
            .map(|(i, candidate)| {
                (
                    (candidate.selected as *const ProviderPlan) as usize,
                    (candidate.row as *const build_providers::plans::ProviderPlanRow) as usize,
                    i,
                )
            })
            .collect();
        index.sort_unstable_by_key(|&(plan_ptr, row_ptr, _)| (plan_ptr, row_ptr));
        Some(index)
    } else {
        None
    };

    validate_selected_synchronous_composition(
        selected.plans(),
        Some(selected.plan_digests()),
        |plan, row| {
        let failure = |reason: String| {
            diagnostics::Diagnostic::error(format!(
                "selected provider `{}` synchronous invocation admission failed: {reason}",
                plan.name,
            )).with_refusal_kind(diagnostics::NativeRefusalKind::TargetProviderInvalid)
        };
        let mut targets = Vec::new();
        let mut direct_entries = Vec::new();
        if !independent.is_empty()
            && let Some(position) = independent
                .iter()
                .position(|entry| entry.plan_digest == selected.plan_digest_for(plan))
        {
            let entry = &independent[position];
            let graph = &independent_graphs[position];
            let req = plan.identities.text(row.requirement_identity);
            let declared_req = plan.identities.text(row.declared_requirement_identity);
            let matched: Vec<_> = entry
                .candidates
                .iter()
                .filter(|(candidate_req, _)| {
                    candidate_req == req || candidate_req == declared_req
                })
                .map(|(_, machine)| *machine)
                .collect();
            if matched.is_empty() {
                return Err(failure(
                    "independent checked row lost its canonical candidate association".into(),
                ));
            }
            for machine in matched {
                let inventory =
                    derive_provider_realization_inventory(entry.module, graph, machine)
                        .map_err(&failure)?;
                for slot in &inventory.provider_slots {
                    if !entry.outgoing_requirements.iter().any(|known| known == slot) {
                        return Err(failure(format!(
                            "independent provider realization inventory names requirement `{slot}` absent from the component's outgoing requirements"
                        )));
                    }
                    if let Some(target) = resolve_slot(slot).map_err(&failure)? {
                        targets.push(target);
                    }
                }
                for invoked_entry in inventory.synchronous_entries {
                    targets.push(invoked_entry.as_boundary_target());
                    direct_entries.push(invoked_entry);
                }
            }
            return Ok(ProviderRowInvocationFacts {
                targets,
                direct_entries,
            });
        }

        // The composition check hands back references into `selected.plans()`,
        // the same rows the candidates borrow, after rejecting repeated plans.
        let matched = if let Some(ref index) = candidates_by_row {
            let key = (
                (plan as *const ProviderPlan) as usize,
                (row as *const build_providers::plans::ProviderPlanRow) as usize,
            );
            index
                .binary_search_by_key(&key, |&(plan_ptr, row_ptr, _)| (plan_ptr, row_ptr))
                .ok()
                .map(|pos| &candidates[index[pos].2])
        } else {
            candidates.iter().find(|candidate| {
                std::ptr::eq(candidate.selected, plan) && std::ptr::eq(candidate.row, row)
            })
        }
        .ok_or_else(|| failure("checked row lost its canonical selection association".into()))?;
        for candidate in &matched.candidates {
            let inventory =
                derive_provider_realization_inventory(module, &calls, candidate.candidate)
                    .map_err(&failure)?;
            for slot in &inventory.provider_slots {
                if let Some(target) = resolve_slot(slot).map_err(&failure)? {
                    targets.push(target);
                }
            }
            for invoked_entry in inventory.synchronous_entries {
                targets.push(invoked_entry.as_boundary_target());
                direct_entries.push(invoked_entry);
            }
        }
        Ok(ProviderRowInvocationFacts {
            targets,
            direct_entries,
        })
    })
    .map_err(|diagnostics| {
        diagnostics
            .into_iter()
            .map(|diagnostic| diagnostic.message)
            .collect::<Vec<_>>()
            .join("; ")
    })
}

pub(crate) fn validate_synchronous_calls_with_analyses(
    artifact: terminal_codec::TerminalArtifactView<'_>,
    selected: &build_providers::selections::SelectedProviderPlanFacts,
    analyses: Option<&terminal_semantics::ModuleAnalyses<'_>>,
) -> Result<(), String> {
    validate_provider_composition_with_analyses(artifact.module(), selected, &[], analyses)
}

fn slot_target(
    selected: &build_providers::selections::SelectedProviderPlanFacts,
    plan: &build_providers::plans::ProviderPlan,
    requirement: &str,
) -> SynchronousBoundaryTarget {
    SynchronousBoundaryTarget::Selected {
        plan: selected.plan_digest_for(plan),
        requirement: Some(requirement.to_owned()),
        label: plan.name.clone(),
    }
}

pub fn matching_folded_constant_dependencies<'plan>(
    artifact: terminal_codec::TerminalArtifactView<'_>,
    target: &str,
    plans: impl IntoIterator<Item = &'plan build_providers::plans::ProviderPlan>,
) -> Result<Vec<Vec<u8>>, String> {
    let module = artifact.module();
    let closure = &module.scalars.folded_constants;
    closure.validate(module).map_err(str::to_owned)?;
    let Some(required_target) = &closure.target else {
        return Ok(Vec::new());
    };
    if required_target != target {
        return Err(format!(
            "folded constant target closure is `{required_target}`, not `{target}`"
        ));
    }
    if closure.dependencies.is_empty() {
        return Ok(Vec::new());
    }
    let mut plans: Vec<_> = plans
        .into_iter()
        .filter(|plan| plan.target == target)
        .map(|plan| (plan.identity_digest(), plan))
        .collect();
    let plans_indexed = plans.len() > 8;
    if plans_indexed {
        plans.sort_unstable_by_key(|(digest, _)| *digest.as_bytes());
    }
    let candidates_by_site: Option<
        Vec<(
            semantic_vocabulary::BoundaryMachineId,
            semantic_vocabulary::MachineId,
            usize,
        )>,
    > = if module.interfaces.provider_candidates.len() > 8 {
        let mut index: Vec<_> = module
            .interfaces
            .provider_candidates
            .iter()
            .enumerate()
            .map(|(i, candidate)| (candidate.boundary, candidate.candidate, i))
            .collect();
        index.sort_unstable_by_key(|&(boundary, machine, _)| (boundary, machine));
        Some(index)
    } else {
        None
    };
    let mut matched = Vec::new();
    for dependency in closure
        .dependencies
        .iter()
        .filter(|dependency| dependency.target == target)
    {
        let requirement = module
            .identities
            .text(dependency.requirement)
            .ok_or("folded constant requirement identity is absent")?;
        let mut matches = 0;
        let mut preimage = None;
        let matching_plans: &[(build_providers::plans::ProviderPlanDigest, &ProviderPlan)] =
            if plans_indexed {
                let start =
                    plans.partition_point(|(digest, _)| digest.as_bytes() < &dependency.plan);
                let end = start
                    + plans[start..]
                        .iter()
                        .take_while(|(digest, _)| digest.as_bytes() == &dependency.plan)
                        .count();
                &plans[start..end]
            } else {
                &plans[..]
            };
        for &(digest, plan) in matching_plans {
            if !plans_indexed && digest.as_bytes() != &dependency.plan {
                continue;
            }
            for row in plan
                .rows
                .iter()
                .filter(|row| plan.identity_text(row.requirement_identity) == requirement)
            {
                let corresponds = match (&dependency.candidate, &row.binding) {
                    (
                        Some(association),
                        build_providers::plans::ProviderBinding::CheckedAdapter {
                            machine_identity,
                            machine_package_identity,
                        },
                    ) => {
                        let candidate_matches =
                            |candidate: &terminal_psi::ProviderCandidateConformance| {
                                candidate.boundary == association.boundary
                                    && candidate.candidate == association.machine
                                    && candidate.provider_declaration == association.declaration
                                    && candidate.source_requirement_identity
                                        == dependency.requirement
                                    && module.identities.text(candidate.provider_identity)
                                        == Some(plan.provider_type.as_str())
                                    && module.identities.text(candidate.source_candidate_identity)
                                        == Some(plan.identity_text(*machine_identity))
                                    && candidate.source_candidate_package_identity
                                        == *machine_package_identity
                            };
                        if let Some(ref index) = candidates_by_site {
                            let key = (association.boundary, association.machine);
                            let start = index.partition_point(|&(b, m, _)| (b, m) < key);
                            index[start..]
                                .iter()
                                .take_while(|&&(b, m, _)| (b, m) == key)
                                .any(|&(_, _, i)| {
                                    candidate_matches(&module.interfaces.provider_candidates[i])
                                })
                        } else {
                            module
                                .interfaces
                                .provider_candidates
                                .iter()
                                .any(candidate_matches)
                        }
                    }
                    (None, build_providers::plans::ProviderBinding::CompilerIntrinsic { .. }) => {
                        true
                    }
                    _ => false,
                };
                if corresponds {
                    matches += 1;
                    preimage = Some(plan.identity_preimage());
                }
            }
        }
        if matches != 1 {
            return Err(format!(
                "folded constant realization `{requirement}` differs from the selected provider plan"
            ));
        }
        matched.push(preimage.expect("one matching normalized plan"));
    }
    if matched.len() > 1 {
        matched.sort();
        matched.dedup();
    }
    Ok(matched)
}

/// A selected row uses the complete canonical service contract, rather than
/// a same-shaped schema supplied beside genuine candidate coordinates.
pub fn validate_selected_service_schemas(
    plans: &[ProviderPlan],
    module: &terminal_psi::TerminalModule,
) -> Result<(), String> {
    if plans.is_empty() {
        return Ok(());
    }
    let mut selection_index: Vec<(
        (&str, Option<semantic_vocabulary::PackageKeyIdentity>),
        usize,
    )> = module
        .interfaces
        .provider_selections
        .iter()
        .enumerate()
        .map(|(index, choice)| ((choice.target.as_str(), choice.provider_package), index))
        .collect();
    selection_index.sort_unstable();
    for selected in plans {
        let plan = selected;
        let key = (plan.target.as_str(), plan.provider_type_package_identity);
        let begin = selection_index.partition_point(|(candidate, _)| *candidate < key);
        let end =
            begin + selection_index[begin..].partition_point(|(candidate, _)| *candidate == key);
        let mut choices = selection_index[begin..end]
            .iter()
            .map(|(_, index)| &module.interfaces.provider_selections[*index])
            .filter(|choice| {
                module.identities.text(choice.provider_declaration)
                    == selected.provider_declaration.as_deref()
                    && module.identities.text(choice.provider_identity)
                        == Some(plan.provider_type.as_str())
            });
        let mut matched = None;
        for choice in &mut choices {
            let application = choice
                .provider_application
                .map(|identity| {
                    module
                        .identities
                        .text(identity)
                        .filter(|value| !value.is_empty())
                        .ok_or_else(|| {
                            "selected provider has an unresolved static value application"
                                .to_owned()
                        })
                })
                .transpose()?;
            if application != plan.application_identity() {
                continue;
            }
            let choice = module.provider_selection(
                &choice.target,
                choice.schema_declaration,
                choice.schema_application,
            )?;
            let schema =
                module.service_schema(choice.schema_declaration, choice.schema_application)?;
            if schema.surface.as_ref() != plan.schema.declaration.as_ref() {
                continue;
            }
            if matched.replace(choice).is_some() {
                return Err(
                    "provider plan has competing canonical selected schema applications".into(),
                );
            }
        }
        if matched.is_none() {
            return Err(
                "provider plan differs from its complete canonical chosen service contract".into(),
            );
        }
    }
    Ok(())
}
