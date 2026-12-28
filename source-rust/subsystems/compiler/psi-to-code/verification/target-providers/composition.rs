// Derives provider realization inventories, validates fused and independent composition, matches folded-constant dependencies, and checks canonical service schemas.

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
    pub provider_slots: Vec<std::sync::Arc<str>>,
    pub synchronous_entries: Vec<SynchronousEntryIdentity>,
}

/// An independently compiled provider module supplying one selected plan.
pub struct IndependentProviderModule<'a> {
    pub plan_digest: build_providers::plans::ProviderPlanDigest, // Matches `SelectedProviderPlanFacts::plan_digest_for`.
    pub module: &'a terminal_psi::TerminalModule, // Independent component's own Terminal module.
    pub candidates: Vec<(std::sync::Arc<str>, semantic_vocabulary::MachineId)>, // `(requirement_text, implementing_machine)` rows.
    pub outgoing_requirements: Vec<std::sync::Arc<str>>, // Declared outgoing provider slots; any undeclared inventory edge fails closed.
}

fn derive_provider_realization_inventory_with_index(
    module: &terminal_psi::TerminalModule,
    calls: &terminal_semantics::synchronous_calls::SynchronousCallGraph<'_>,
    candidate: semantic_vocabulary::MachineId,
    service_index: Option<&ServiceEntryIndex<'_>>,
) -> Result<ProviderRealizationInventory, String> {
    let (reached, callback_invocations) = calls.from_root_with_callback_invocations(candidate)?;
    let mut provider_slots = Vec::with_capacity(reached.boundaries.len());
    let mut service_ids = Vec::with_capacity(callback_invocations.len());
    for machine in &reached.machines {
        service_ids.extend_from_slice(&machine.contract.published_synchronous_entries);
    }
    service_ids.extend(callback_invocations);
    for boundary in reached.boundaries {
        let declaration = module
            .boundary_machine(boundary)
            .ok_or_else(|| "invoked boundary has no canonical declaration".to_owned())?;
        let requirement = module
            .identities
            .text(declaration.identity)
            .filter(|text| !text.is_empty())
            .ok_or_else(|| "invoked boundary has no canonical identity".to_owned())?;
        provider_slots.push(std::sync::Arc::from(requirement));
        service_ids.extend_from_slice(&declaration.published_synchronous_entries);
    }
    if service_ids.len() > 1 {
        if !service_ids.is_sorted() {
            service_ids.sort_unstable();
        }
        service_ids.dedup();
    }
    let mut synchronous_entries = Vec::with_capacity(service_ids.len());
    for service in service_ids {
        let entry = match service_index {
            Some(index) => index.resolve(module, service)?,
            None => service_entry_identity(module, service)?,
        };
        synchronous_entries.push(entry);
    }
    if provider_slots.len() > 1 {
        if !provider_slots.is_sorted() {
            provider_slots.sort_unstable();
        }
        provider_slots.dedup();
    }
    if synchronous_entries.len() > 1 {
        if !synchronous_entries.is_sorted() {
            synchronous_entries.sort_unstable();
        }
        synchronous_entries.dedup();
    }
    Ok(ProviderRealizationInventory {
        provider_slots,
        synchronous_entries,
    })
}

struct ServiceEntryIndex<'a> {
    /// Sorted by `application`, retaining the earliest matching `(schema_index, is_schema_fallback)`.
    rows: Vec<(
        &'a str,
        Option<&'a str>,
        Option<semantic_vocabulary::PackageKeyIdentity>,
    )>,
}

impl<'a> ServiceEntryIndex<'a> {
    fn build(module: &'a terminal_psi::TerminalModule) -> Self {
        let mut raw: Vec<(
            &'a str,
            usize,
            bool,
            usize,
            Option<&'a str>,
            Option<semantic_vocabulary::PackageKeyIdentity>,
        )> = Vec::new();
        for (schema_index, schema) in module.interfaces.service_schemas.iter().enumerate() {
            for (recv_index, receiver) in schema.surface.receiver_applications.iter().enumerate() {
                let app = schema.surface.identity_text(receiver.application);
                let declaration = if receiver.argument_identities.is_empty()
                    && receiver.lifetime_argument_identities.is_empty()
                {
                    let trait_name = schema.surface.identity_text(receiver.trait_name);
                    (!trait_name.is_empty() && trait_name != app).then_some(trait_name)
                } else {
                    None
                };
                raw.push((
                    app,
                    schema_index,
                    false,
                    recv_index,
                    declaration,
                    receiver.trait_package_identity,
                ));
            }
            if let Some(app) = module.identities.text(schema.application) {
                let unparameterized =
                    schema
                        .surface
                        .receiver_applications
                        .first()
                        .is_none_or(|receiver| {
                            receiver.argument_identities.is_empty()
                                && receiver.lifetime_argument_identities.is_empty()
                        });
                let declaration = if unparameterized {
                    let trait_name = schema.surface.identity_text(schema.surface.trait_name);
                    (!trait_name.is_empty() && trait_name != app).then_some(trait_name)
                } else {
                    None
                };
                raw.push((
                    app,
                    schema_index,
                    true,
                    0,
                    declaration,
                    schema.surface.trait_package_identity,
                ));
            }
        }
        // Sort by `(app, schema_index, is_schema_fallback, recv_index)` before
        // deduplicating on `app` so we preserve the linear scan's exact first-match
        // precedence: earlier schemas win, and receiver applications beat fallbacks.
        if raw.len() > 1
            && !raw.is_sorted_by(|left, right| {
                (left.0, left.1, left.2, left.3) <= (right.0, right.1, right.2, right.3)
            })
        {
            raw.sort_unstable_by(|left, right| {
                left.0
                    .cmp(right.0)
                    .then_with(|| left.1.cmp(&right.1))
                    .then_with(|| left.2.cmp(&right.2))
                    .then_with(|| left.3.cmp(&right.3))
            });
        }
        raw.dedup_by(|right, left| left.0 == right.0);
        let rows = raw
            .into_iter()
            .map(|(app, _, _, _, declaration, pkg)| (app, declaration, pkg))
            .collect();
        Self { rows }
    }

    fn resolve(
        &self,
        module: &terminal_psi::TerminalModule,
        service: semantic_vocabulary::ServiceId,
    ) -> Result<SynchronousEntryIdentity, String> {
        let declaration = module.service(service).ok_or_else(|| {
            "published synchronous entry references an unknown service".to_owned()
        })?;
        let application = module
            .identities
            .text(declaration.identity)
            .filter(|text| !text.is_empty())
            .ok_or_else(|| "published synchronous entry has no canonical identity".to_owned())?;
        let (matched_declaration, matched_package) = match self
            .rows
            .binary_search_by_key(&application, |&(app, _, _)| app)
        {
            Ok(pos) => (self.rows[pos].1.map(std::sync::Arc::from), self.rows[pos].2),
            Err(_) => (None, None),
        };
        Ok(SynchronousEntryIdentity {
            application: std::sync::Arc::from(application),
            declaration: matched_declaration,
            package: matched_package,
        })
    }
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
                    matched_declaration = Some(std::sync::Arc::from(trait_name));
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
                    matched_declaration = Some(std::sync::Arc::from(trait_name));
                }
            }
            matched_package = schema.surface.trait_package_identity;
            break;
        }
    }
    Ok(SynchronousEntryIdentity {
        application: std::sync::Arc::from(application),
        declaration: matched_declaration,
        package: matched_package,
    })
}

/// Validate complete-graph acyclicity and reachable `invokes` entry-ceiling
/// coverage across every selected provider (both fused and independently
/// compiled component providers).
#[cfg(test)]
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
    let independent_by_digest: Vec<(build_providers::plans::ProviderPlanDigest, usize)> =
        if independent.is_empty() {
            Vec::new()
        } else {
            let mut rows: Vec<_> = independent
                .iter()
                .enumerate()
                .map(|(index, entry)| (entry.plan_digest, index))
                .collect();
            if rows.len() > 1 && !rows.is_sorted_by_key(|&(digest, index)| (digest, index)) {
                rows.sort_unstable_by_key(|&(digest, index)| (digest, index));
            }
            rows
        };
    let candidates = if independent.is_empty() {
        selected_checked_candidates_for(selected.plans().iter(), module)?
    } else {
        let fused_plans = selected
            .plans_with_digests()
            .filter(|(_, digest)| {
                independent_by_digest
                    .binary_search_by_key(digest, |&(known, _)| known)
                    .is_err()
            })
            .map(|(plan, _)| plan);
        selected_checked_candidates_for(fused_plans, module)?
    };
    let calls = match analyses {
        Some(analyses) if std::ptr::eq(analyses.module(), module) => analyses.calls(),
        _ => terminal_semantics::synchronous_calls::SynchronousCallGraph::new(module)?,
    };
    let module_service_index = (!candidates.is_empty()).then(|| ServiceEntryIndex::build(module));
    let mut independent_graphs = Vec::with_capacity(independent.len());
    let mut independent_service_indices = Vec::with_capacity(independent.len());
    let mut independent_outgoing_offsets: Vec<usize> = Vec::with_capacity(independent.len() + 1);
    let mut independent_outgoing_names: Vec<&str> = Vec::new();
    independent_outgoing_offsets.push(0);
    for entry in independent {
        independent_graphs
            .push(terminal_semantics::synchronous_calls::SynchronousCallGraph::new(entry.module)?);
        independent_service_indices.push(ServiceEntryIndex::build(entry.module));
        let outgoing_start = independent_outgoing_names.len();
        independent_outgoing_names.extend(entry.outgoing_requirements.iter().map(AsRef::as_ref));
        let tail = &mut independent_outgoing_names[outgoing_start..];
        if tail.len() > 1 && !tail.is_sorted() {
            tail.sort_unstable();
        }
        independent_outgoing_offsets.push(independent_outgoing_names.len());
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
                requirement_slots.push((requirement.as_ref(), plan));
            }
        }
    }
    if requirement_slots.len() > 1 {
        if !requirement_slots.is_sorted_by_key(|(requirement, _)| *requirement) {
            requirement_slots.sort_by_key(|(requirement, _)| *requirement);
        }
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
        if !index.is_sorted_by_key(|&(plan_ptr, row_ptr, _)| (plan_ptr, row_ptr)) {
            index.sort_unstable_by_key(|&(plan_ptr, row_ptr, _)| (plan_ptr, row_ptr));
        }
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
            && let target_digest = selected.plan_digest_for(plan)
            && let pos = independent_by_digest.partition_point(|&(digest, _)| digest < target_digest)
            && let Some(&(_, position)) = independent_by_digest
                .get(pos)
                .filter(|&&(digest, _)| digest == target_digest)
        {
            let entry = &independent[position];
            let graph = &independent_graphs[position];
            let entry_service_index = &independent_service_indices[position];
            let outgoing_sorted = &independent_outgoing_names
                [independent_outgoing_offsets[position]..independent_outgoing_offsets[position + 1]];
            let req = plan.identities.text(row.requirement_identity);
            let declared_req = plan.identities.text(row.declared_requirement_identity);
            let matched: Vec<_> = entry
                .candidates
                .iter()
                .filter(|(candidate_req, _)| {
                    candidate_req.as_ref() == req || candidate_req.as_ref() == declared_req
                })
                .map(|(_, machine)| *machine)
                .collect();
            if matched.is_empty() {
                return Err(failure(
                    "independent checked row lost its canonical candidate association".into(),
                ));
            }
            for machine in matched {
                let inventory = derive_provider_realization_inventory_with_index(
                    entry.module,
                    graph,
                    machine,
                    Some(entry_service_index),
                )
                .map_err(&failure)?;
                for slot in &inventory.provider_slots {
                    if outgoing_sorted.binary_search(&slot.as_ref()).is_err() {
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
            let inventory = derive_provider_realization_inventory_with_index(
                module,
                &calls,
                candidate.candidate,
                module_service_index.as_ref(),
            )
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
        requirement: Some(std::sync::Arc::from(requirement)),
        label: std::sync::Arc::from(plan.name.as_ref()),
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
    if required_target.as_ref() != target {
        return Err(format!(
            "folded constant target closure is `{required_target}`, not `{target}`"
        ));
    }
    if !closure
        .dependencies
        .iter()
        .any(|dependency| dependency.target.as_ref() == target)
    {
        return Ok(Vec::new());
    }
    let mut plans: Vec<_> = plans
        .into_iter()
        .filter(|plan| plan.target.as_ref() == target)
        .map(|plan| (plan.identity_digest(), plan))
        .collect();
    let plans_indexed = plans.len() > 8;
    if plans_indexed && !plans.is_sorted_by_key(|(digest, _)| *digest.as_bytes()) {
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
        if !index.is_sorted_by_key(|&(boundary, machine, _)| (boundary, machine)) {
            index.sort_unstable_by_key(|&(boundary, machine, _)| (boundary, machine));
        }
        Some(index)
    } else {
        None
    };
    let mut matched = Vec::new();
    for dependency in closure
        .dependencies
        .iter()
        .filter(|dependency| dependency.target.as_ref() == target)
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
                                        == Some(plan.provider_type.as_ref())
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
        if !matched.is_sorted() {
            matched.sort_unstable();
        }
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
    let selection_index = (plans.len() > 1 && module.interfaces.provider_selections.len() > 8)
        .then(|| {
            let mut index: Vec<(
                (&str, Option<semantic_vocabulary::PackageKeyIdentity>),
                usize,
            )> = module
                .interfaces
                .provider_selections
                .iter()
                .enumerate()
                .map(|(index, choice)| ((choice.target.as_ref(), choice.provider_package), index))
                .collect();
            if index.len() > 1 && !index.is_sorted() {
                index.sort_unstable();
            }
            index
        });
    for selected in plans {
        let plan = selected;
        let mut matched = None;
        let mut check_choice = |choice_index: usize| -> Result<(), String> {
            let choice = &module.interfaces.provider_selections[choice_index];
            if module.identities.text(choice.provider_declaration)
                != selected.provider_declaration.as_deref()
                || module.identities.text(choice.provider_identity)
                    != Some(plan.provider_type.as_ref())
            {
                return Ok(());
            }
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
                return Ok(());
            }
            let choice = module.provider_selection(
                &choice.target,
                choice.schema_declaration,
                choice.schema_application,
            )?;
            let schema =
                module.service_schema(choice.schema_declaration, choice.schema_application)?;
            if schema.surface.as_ref() != plan.schema.declaration.as_ref() {
                return Ok(());
            }
            if matched.replace(choice).is_some() {
                return Err(
                    "provider plan has competing canonical selected schema applications".into(),
                );
            }
            Ok(())
        };
        if let Some(ref index) = selection_index {
            let key = (plan.target.as_ref(), plan.provider_type_package_identity);
            let begin = index.partition_point(|(candidate, _)| *candidate < key);
            let end = begin + index[begin..].partition_point(|(candidate, _)| *candidate == key);
            for &(_, pos) in &index[begin..end] {
                check_choice(pos)?;
            }
        } else {
            for (pos, choice) in module.interfaces.provider_selections.iter().enumerate() {
                if choice.target.as_ref() == plan.target.as_ref()
                    && choice.provider_package == plan.provider_type_package_identity
                {
                    check_choice(pos)?;
                }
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

#[cfg(test)]
mod tests {
    use super::*;
    use build_providers::plans::{
        ProviderIdentityTable, ServiceReceiverApplication, ServiceSurface,
    };
    use semantic_vocabulary::{MachineId, PackageKeyIdentity, ServiceId};
    use terminal_psi::{
        ServiceDeclaration, TerminalIdentityTableBuilder, TerminalModule, TerminalServiceSchema,
    };

    #[test]
    fn service_entry_index_matches_linear_resolution_precedence() {
        let pkg_a = PackageKeyIdentity::from_digest([1u8; 32]).unwrap();
        let pkg_b = PackageKeyIdentity::from_digest([2u8; 32]).unwrap();

        let mut mod_ids = TerminalIdentityTableBuilder::default();
        let id_recv_app = mod_ids.intern("pkg::ServiceApp");
        let id_fallback_app = mod_ids.intern("pkg::FallbackApp");
        let id_param_app = mod_ids.intern("pkg::Param<u64>");
        let id_unknown_app = mod_ids.intern("pkg::Unknown");
        let id_decl_a = mod_ids.intern("pkg::SchemaA");
        let id_decl_b = mod_ids.intern("pkg::SchemaB");

        let mut s1_ids = ProviderIdentityTable::default();
        let s1_app = s1_ids.intern("pkg::ServiceApp");
        let s1_trait = s1_ids.intern("ServiceTrait");
        let s1_param_app = s1_ids.intern("pkg::Param<u64>");
        let s1_param_trait = s1_ids.intern("Param");
        let s1_arg = s1_ids.intern("u64");
        let surface1 = std::sync::Arc::new(ServiceSurface {
            trait_name: s1_trait,
            trait_package_identity: Some(pkg_b),
            receiver_applications: vec![
                ServiceReceiverApplication {
                    application: s1_app,
                    trait_name: s1_trait,
                    trait_package_identity: Some(pkg_a),
                    argument_identities: vec![],
                    lifetime_argument_identities: vec![],
                    requirement_identities: vec![],
                },
                ServiceReceiverApplication {
                    application: s1_param_app,
                    trait_name: s1_param_trait,
                    trait_package_identity: Some(pkg_a),
                    argument_identities: vec![s1_arg],
                    lifetime_argument_identities: vec![],
                    requirement_identities: vec![],
                },
            ],
            identities: s1_ids,
            ..ServiceSurface::default()
        });

        let mut s2_ids = ProviderIdentityTable::default();
        let s2_trait = s2_ids.intern("FallbackTrait");
        let surface2 = std::sync::Arc::new(ServiceSurface {
            trait_name: s2_trait,
            trait_package_identity: Some(pkg_b),
            receiver_applications: vec![],
            identities: s2_ids,
            ..ServiceSurface::default()
        });

        let mut module = TerminalModule::for_entry(MachineId::new(1).unwrap());
        module.identities = mod_ids.build();
        module.interfaces.service_schemas = vec![
            TerminalServiceSchema {
                declaration: id_decl_a,
                application: id_recv_app,
                surface: surface1,
            },
            TerminalServiceSchema {
                declaration: id_decl_b,
                application: id_fallback_app,
                surface: surface2,
            },
        ];
        let services = [
            ServiceId::new(1).unwrap(),
            ServiceId::new(2).unwrap(),
            ServiceId::new(3).unwrap(),
            ServiceId::new(4).unwrap(),
        ];
        module.interfaces.services = vec![
            ServiceDeclaration {
                id: services[0],
                identity: id_recv_app,
                parents: Vec::new(),
            },
            ServiceDeclaration {
                id: services[1],
                identity: id_fallback_app,
                parents: Vec::new(),
            },
            ServiceDeclaration {
                id: services[2],
                identity: id_param_app,
                parents: Vec::new(),
            },
            ServiceDeclaration {
                id: services[3],
                identity: id_unknown_app,
                parents: Vec::new(),
            },
        ];

        let index = ServiceEntryIndex::build(&module);
        for service in services {
            assert_eq!(
                index.resolve(&module, service).unwrap(),
                service_entry_identity(&module, service).unwrap()
            );
        }
    }
}
