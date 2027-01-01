// Indexed precomputation of checked-provider boundary bodies and access-view
// field accessors for a `TerminalModule`.
//
// Built lazily once per `ModuleAnalyses` so `boundary_call_write_effect` and
// `derive_write_frames` do O(log B) lookups instead of repeatedly decoding
// service schemas and linearly scanning `access_view_plans` and `machines`.

use semantic_vocabulary::{BoundaryMachineId, MachineId, ServiceId};
use terminal_psi::{
    BoundaryMachineDeclaration, CheckedBoundaryExecution, OperationKind, TerminalAccessorKind,
    TerminalIdentityIndex, TerminalModule,
};

use super::MachineSlots;

#[derive(Clone, Copy)]
enum ServiceSelectionState {
    Unique(TerminalIdentityIndex, TerminalIdentityIndex),
    Conflict,
}

pub struct BoundaryProviderIndex {
    checked_provider_by_boundary: Box<[(BoundaryMachineId, MachineId)]>,
    checked_provider_ids: Box<[BoundaryMachineId]>,
    access_view_by_boundary: Box<[(BoundaryMachineId, Option<(usize, TerminalAccessorKind)>)]>,
}

impl BoundaryProviderIndex {
    pub fn new(module: &TerminalModule, machine_slots: &MachineSlots) -> Self {
        let access_view_by_boundary = build_access_view_index(module);
        let checked_provider_by_boundary = build_checked_provider_index(module, machine_slots);
        let checked_provider_ids = checked_provider_by_boundary
            .iter()
            .map(|&(boundary_id, _)| boundary_id)
            .collect::<Vec<_>>()
            .into_boxed_slice();
        Self {
            checked_provider_by_boundary,
            checked_provider_ids,
            access_view_by_boundary,
        }
    }

    #[inline]
    pub fn checked_provider_body(&self, boundary: BoundaryMachineId) -> Option<MachineId> {
        let position = self
            .checked_provider_by_boundary
            .binary_search_by_key(&boundary, |&(candidate, _)| candidate)
            .ok()?;
        Some(self.checked_provider_by_boundary[position].1)
    }

    #[inline]
    pub fn checked_provider_ids(&self) -> &[BoundaryMachineId] {
        &self.checked_provider_ids
    }

    /// Returns `Some(Some((plan_index, kind)))` when `boundary` uniquely maps
    /// to one accessor entry, `Some(None)` when it appears multiple times, and
    /// `None` when absent from `access_view_plans`.
    #[inline]
    pub fn unique_access_view_accessor(
        &self,
        boundary: BoundaryMachineId,
    ) -> Option<(usize, TerminalAccessorKind)> {
        let position = self
            .access_view_by_boundary
            .binary_search_by_key(&boundary, |&(candidate, _)| candidate)
            .ok()?;
        self.access_view_by_boundary[position].1
    }
}

fn build_access_view_index(
    module: &TerminalModule,
) -> Box<[(BoundaryMachineId, Option<(usize, TerminalAccessorKind)>)]> {
    if module.access.access_view_plans.is_empty() {
        return Box::default();
    }
    let mut raw: Vec<(BoundaryMachineId, (usize, TerminalAccessorKind))> = Vec::new();
    for (plan_index, plan) in module.access.access_view_plans.iter().enumerate() {
        for field in &plan.fields {
            for entry in &field.operations {
                raw.push((entry.boundary, (plan_index, entry.kind)));
            }
        }
    }
    if raw.is_empty() {
        return Box::default();
    }
    if raw.len() > 1 && !raw.is_sorted_by_key(|&(boundary, _)| boundary) {
        raw.sort_unstable_by_key(|&(boundary, _)| boundary);
    }
    let mut collapsed: Vec<(BoundaryMachineId, Option<(usize, TerminalAccessorKind)>)> =
        Vec::with_capacity(raw.len());
    let mut index = 0usize;
    while index < raw.len() {
        let boundary = raw[index].0;
        let first_value = raw[index].1;
        let mut end = index + 1;
        while end < raw.len() && raw[end].0 == boundary {
            end += 1;
        }
        collapsed.push((boundary, (end - index == 1).then_some(first_value)));
        index = end;
    }
    collapsed.into_boxed_slice()
}

fn build_checked_provider_index(
    module: &TerminalModule,
    machine_slots: &MachineSlots,
) -> Box<[(BoundaryMachineId, MachineId)]> {
    if module.interfaces.provider_selections.is_empty()
        || module.interfaces.boundary_machines.is_empty()
    {
        return Box::default();
    }
    let mut external_requirements: Vec<TerminalIdentityIndex> = module
        .interfaces
        .external_providers
        .iter()
        .map(|external| external.requirement_identity)
        .collect();
    if external_requirements.len() > 1 {
        external_requirements.sort_unstable();
        external_requirements.dedup();
    }

    let mut services_by_id: Vec<(ServiceId, TerminalIdentityIndex)> = module
        .interfaces
        .services
        .iter()
        .map(|service| (service.id, service.identity))
        .collect();
    if services_by_id.len() > 1 && !services_by_id.is_sorted_by_key(|&(id, _)| id) {
        services_by_id.sort_unstable_by_key(|&(id, _)| id);
    }

    // Group provider selections by `(schema_declaration, schema_application)` so
    // each distinct service schema is decoded at most once.
    let mut selection_indices: Vec<usize> =
        (0..module.interfaces.provider_selections.len()).collect();
    selection_indices.sort_unstable_by_key(|&index| {
        let choice = &module.interfaces.provider_selections[index];
        (choice.schema_declaration, choice.schema_application)
    });

    let mut raw_service_selections: Vec<(&str, (TerminalIdentityIndex, TerminalIdentityIndex))> =
        Vec::new();
    let mut covered_texts: Vec<&str> = Vec::new();
    let mut group_start = 0usize;
    while group_start < selection_indices.len() {
        let first_choice = &module.interfaces.provider_selections[selection_indices[group_start]];
        let group_key = (
            first_choice.schema_declaration,
            first_choice.schema_application,
        );
        let mut group_end = group_start + 1;
        while group_end < selection_indices.len() {
            let next_choice = &module.interfaces.provider_selections[selection_indices[group_end]];
            if (
                next_choice.schema_declaration,
                next_choice.schema_application,
            ) != group_key
            {
                break;
            }
            group_end += 1;
        }
        let Ok(schema) = module.service_schema(group_key.0, group_key.1) else {
            group_start = group_end;
            continue;
        };
        covered_texts.clear();
        if let Some(app_text) = module.identities.text(group_key.1) {
            covered_texts.push(app_text);
        }
        for app in &schema.surface.receiver_applications {
            covered_texts.push(schema.surface.identity_text(app.application));
            covered_texts.push(schema.surface.identity_text(app.trait_name));
        }
        if covered_texts.len() > 1 {
            covered_texts.sort_unstable();
            covered_texts.dedup();
        }
        for &choice_index in &selection_indices[group_start..group_end] {
            let choice = &module.interfaces.provider_selections[choice_index];
            for &text in &covered_texts {
                raw_service_selections.push((
                    text,
                    (choice.provider_identity, choice.provider_declaration),
                ));
            }
        }
        group_start = group_end;
    }
    if raw_service_selections.len() > 1 {
        raw_service_selections.sort_unstable_by_key(|&(text, _)| text);
    }
    let mut service_selections: Vec<(&str, ServiceSelectionState)> = Vec::new();
    let mut sel_index = 0usize;
    while sel_index < raw_service_selections.len() {
        let text = raw_service_selections[sel_index].0;
        let first_provider = raw_service_selections[sel_index].1;
        let mut state = ServiceSelectionState::Unique(first_provider.0, first_provider.1);
        let mut sel_end = sel_index + 1;
        while sel_end < raw_service_selections.len() && raw_service_selections[sel_end].0 == text {
            if raw_service_selections[sel_end].1 != first_provider {
                state = ServiceSelectionState::Conflict;
            }
            sel_end += 1;
        }
        service_selections.push((text, state));
        sel_index = sel_end;
    }

    let mut candidate_indices: Vec<usize> =
        (0..module.interfaces.provider_candidates.len()).collect();
    candidate_indices.sort_unstable_by_key(|&index| {
        let row = &module.interfaces.provider_candidates[index];
        (
            row.boundary,
            row.provider_identity,
            row.provider_declaration.identity(),
        )
    });

    let unsafe_write_services = super::resolve_unsafe_write_services(module);
    let mut resolved: Vec<(BoundaryMachineId, MachineId)> = Vec::new();
    for declaration in &module.interfaces.boundary_machines {
        if !declaration
            .declaration
            .as_ref()
            .is_some_and(|decl| decl.execution == CheckedBoundaryExecution::Provider)
        {
            continue;
        }
        if external_requirements
            .binary_search(&declaration.identity)
            .is_ok()
        {
            continue;
        }
        let Some(service_id) = declaration.owning_service else {
            continue;
        };
        let Some(service_identity) = lookup_first_service(&services_by_id, service_id) else {
            continue;
        };
        let Some(service_text) = module.identities.text(service_identity) else {
            continue;
        };
        let Ok(sel_pos) = service_selections.binary_search_by_key(&service_text, |&(text, _)| text)
        else {
            continue;
        };
        let ServiceSelectionState::Unique(provider_identity, provider_declaration) =
            service_selections[sel_pos].1
        else {
            continue;
        };
        let Some(candidate) = unique_candidate(
            module,
            &candidate_indices,
            declaration.id,
            provider_identity,
            provider_declaration,
        ) else {
            continue;
        };
        if checked_candidate_body_indexed(
            module,
            machine_slots,
            unsafe_write_services,
            declaration,
            candidate,
        ) {
            resolved.push((declaration.id, candidate));
        }
    }
    if resolved.len() > 1 && !resolved.is_sorted_by_key(|&(id, _)| id) {
        resolved.sort_unstable_by_key(|&(id, _)| id);
    }
    resolved.into_boxed_slice()
}

#[inline]
fn lookup_first_service(
    services_by_id: &[(ServiceId, TerminalIdentityIndex)],
    target: ServiceId,
) -> Option<TerminalIdentityIndex> {
    let position = services_by_id.partition_point(|&(id, _)| id < target);
    services_by_id
        .get(position)
        .filter(|&&(id, _)| id == target)
        .map(|&(_, identity)| identity)
}

fn unique_candidate(
    module: &TerminalModule,
    candidate_indices: &[usize],
    boundary: BoundaryMachineId,
    provider_identity: TerminalIdentityIndex,
    provider_declaration: TerminalIdentityIndex,
) -> Option<MachineId> {
    let key = (boundary, provider_identity, provider_declaration);
    let start = candidate_indices.partition_point(|&index| {
        let row = &module.interfaces.provider_candidates[index];
        (
            row.boundary,
            row.provider_identity,
            row.provider_declaration.identity(),
        ) < key
    });
    let mut chosen: Option<MachineId> = None;
    for &index in &candidate_indices[start..] {
        let row = &module.interfaces.provider_candidates[index];
        let row_key = (
            row.boundary,
            row.provider_identity,
            row.provider_declaration.identity(),
        );
        if row_key != key {
            break;
        }
        match chosen {
            Some(previous) if previous != row.candidate => return None,
            _ => chosen = Some(row.candidate),
        }
    }
    chosen
}

fn checked_candidate_body_indexed(
    module: &TerminalModule,
    machine_slots: &MachineSlots,
    unsafe_write_services: [Option<ServiceId>; 2],
    declaration: &BoundaryMachineDeclaration,
    candidate: MachineId,
) -> bool {
    let Some(slot) = machine_slots.slot(candidate) else {
        return false;
    };
    let body = &module.machines[slot];
    let has_address_parameter = body.parameters.iter().any(|actual| {
        matches!(
            actual.scalar_type,
            semantic_vocabulary::ScalarType::Integer(integer) if integer.is_address()
        )
    });
    if has_address_parameter {
        let reach = body.contract.published_service_ceiling.as_slice();
        let has_native_write_reach = !reach.is_empty()
            && unsafe_write_services
                .into_iter()
                .flatten()
                .any(|service_id| reach.binary_search(&service_id).is_ok());
        if has_native_write_reach
            || !body.operations().all(|operation| {
                matches!(
                    crate::storage::native_borrows::required_authority(module, operation),
                    Ok(None)
                ) && !matches!(
                    operation.kind,
                    OperationKind::PortWrite { .. } | OperationKind::RegisterAccess { .. }
                )
            })
        {
            return false;
        }
    }
    declaration.result.matches_machine_result(&body.result)
        && body.parameters.len() == declaration.scalar_parameters.len()
        && body
            .parameters
            .iter()
            .zip(&declaration.scalar_parameters)
            .enumerate()
            .all(|(index, (actual, expected))| {
                actual.scalar_type == *expected
                    && actual.secrecy == declaration.scalar_parameter_secrecy(index)
            })
        && body.structural_parameters.len() == declaration.structural_parameters.len()
        && body
            .structural_parameters
            .iter()
            .zip(&declaration.structural_parameters)
            .all(|(actual, expected)| {
                actual.position == expected.position
                    && actual.structural_type == expected.structural_type
                    && actual.access == expected.access
                    && actual.multiplicity == expected.multiplicity
            })
}
