//! Derive host service roles from the checked Product and its selected providers.

use super::super::input::PolicySource;
use build_providers::acceptance::AcceptedSemanticBinding;
use build_providers::plans::ServiceSchema;
use diagnostics::Diagnostic;
use review_evidence::record::SemanticBindingReviewCandidate;

use super::super::declarations::unavailable;
use build_providers::acceptance::AcceptedSemanticBindingRole as Role;
use review_evidence::record::{PackagePolicyBaseline, PackagePolicyCallableRole};

/// Retain the declaration that actually supplies a proposed role. ProcessExit
/// belongs to core, while the reviewed binding names its selected provider.
pub(in crate::planning::package_review) fn checked_service(
    input: &PolicySource<'_>,
    selected: &compiler::SelectedProviderResult,
    binding: &AcceptedSemanticBinding,
) -> Result<(symbols::SymbolHandle, ServiceSchema), Vec<Diagnostic>> {
    let selected_plan = binding
        .selected_provider_plan_digest()
        .map(|digest| {
            let mut plans = selected.plans().plans().iter().filter(|plan| {
                plan.identity_digest() == digest
                    && plan.provider_type_package_identity == Some(binding.package())
                    && plan.origin_package_identity == Some(binding.package())
            });
            match (plans.next(), plans.next()) {
                (Some(plan), None) => Ok(plan),
                _ => Err(unavailable(
                    "the uniquely selected provider of a semantic binding",
                )),
            }
        })
        .transpose()?;
    let slot = compiler::reviewed_service_declaration(input.typed(), binding)?;
    input.nominal(slot.symbol)?;
    let declaration = ServiceSchema::from_declaration(
        input
            .accepted()
            .slot_schema(slot.symbol)
            .ok_or_else(|| unavailable("the complete checked role declaration schema"))?,
    );
    let schema = if let Some(plan) = selected_plan {
        if plan.schema.declaration_identity_digest() != declaration.declaration_identity_digest() {
            return Err(unavailable(
                "a selected schema differing from the owned declaration",
            ));
        }
        plan.schema.clone()
    } else {
        declaration
    };
    if schema.identity_digest() != binding.normalized_schema_digest() {
        return Err(unavailable("a mismatched semantic role schema digest"));
    }
    Ok((slot.symbol, schema))
}

/// Review exact package-owned service references of the consumer's callable
/// contracts and its Build-selected physical entry. The supplier itself gets no
/// authority merely for declaring a service with one of the discovery names.
fn host_services(
    source_services: &[super::super::services::ReviewedService],
    input: &PolicySource<'_>,
    selected: &compiler::SelectedProviderResult,
    policy: &PackagePolicyBaseline,
    target: target::TargetProfile,
) -> Result<Vec<SemanticBindingReviewCandidate>, Vec<Diagnostic>> {
    let mut services: Vec<_> = policy
        .callables
        .callables
        .iter()
        .filter(|row| {
            matches!(
                row.role,
                PackagePolicyCallableRole::Build
                    | PackagePolicyCallableRole::Public
                    | PackagePolicyCallableRole::Boundary
            )
        })
        .flat_map(super::super::callables::referenced_services)
        .cloned()
        .collect();
    let module = input.accepted().module();
    if module
        .interfaces
        .program_entry_contracts
        .iter()
        .any(|entry| entry.target == target.target_name())
    {
        let entry = module
            .program_entry_contract(target.target_name())
            .map_err(|e| unavailable(&e))?;
        let machine = module
            .machine(entry.entry)
            .ok_or_else(|| unavailable("the checked physical entry machine"))?;
        if let Some(reach) = &machine.contract.declared_service_reach {
            services.extend(super::super::services::reviewed_services(
                source_services,
                reach,
            )?);
        }
    }
    if services.is_empty() {
        return Ok(Vec::new());
    }
    if services.len() > 1 && !services.windows(2).all(|pair| pair[0] < pair[1]) {
        if !services.is_sorted() {
            services.sort_unstable();
        }
        services.dedup();
    }
    const HOST_ROLES: [(&str, Role); 2] = [
        ("FilesystemHost", Role::FilesystemHostService),
        ("TimeHost", Role::TimeHostService),
    ];
    let source = input.typed();
    let mut referenced = [None, None];
    let mut product = [None, None];
    for slot in source.traits().iter().filter(|slot| slot.is_boundary) {
        let display = source.symbols.display_path(slot.symbol, "::");
        let role_index = match display.as_str() {
            "FilesystemHost" => 0,
            "TimeHost" => 1,
            _ => continue,
        };
        let Some(owner) = source.symbols.symbol_package_identity(slot.symbol) else {
            continue;
        };
        let lookup = input.nominal(slot.symbol)?.into();
        let Some(slot_idx) = lookup_sorted(&services, &lookup) else {
            continue;
        };
        let service = &services[slot_idx];
        if referenced[role_index]
            .replace(service)
            .is_some_and(|prior| prior != service)
        {
            return Err(unavailable("an ambiguous consumer service role"));
        }
        if source
            .symbols
            .symbol_is_in_dependency_scope(slot.symbol, source_provenance::DependencyScope::Product)
            && product[role_index].replace((owner, slot)).is_some()
        {
            return Err(unavailable("the consumer's referenced service declaration"));
        }
    }
    let mut rows = Vec::new();
    for (role_index, (path, role)) in HOST_ROLES.into_iter().enumerate() {
        if referenced[role_index].is_none() {
            continue;
        }
        let (owner, slot) = product[role_index]
            .ok_or_else(|| unavailable("the consumer's referenced service declaration"))?;
        let schema = ServiceSchema::from_declaration(
            input
                .accepted()
                .slot_schema(slot.symbol)
                .ok_or_else(|| unavailable("the consumer's referenced service schema"))?,
        );
        let binding =
            AcceptedSemanticBinding::new_service(role, owner, path, schema.identity_digest())
                .map_err(unavailable)?;
        let (_, schema) = checked_service(input, selected, &binding)?;
        rows.push(SemanticBindingReviewCandidate::new(binding, schema));
    }
    Ok(rows)
}

pub(in crate::planning::package_review) fn candidates(
    source_services: &[super::super::services::ReviewedService],
    input: &PolicySource<'_>,
    selected: &compiler::SelectedProviderResult,
    policy: &PackagePolicyBaseline,
    target: target::TargetProfile,
) -> Result<Vec<SemanticBindingReviewCandidate>, Vec<Diagnostic>> {
    let mut rows = host_services(source_services, input, selected, policy, target)?;
    rows.extend(super::super::hosted_services::nominations(input, selected)?);
    // Consent can constrain an active role. Only a new nomination produces
    // a candidate; replaying an old binding must not nominate its supplier.
    for candidate in &rows {
        let fresh = candidate.binding();
        if let Some(previous) = input.sources().accepted_semantic_binding(fresh.role())
            && (fresh.package() != previous.package()
                || fresh.declaration_path() != previous.declaration_path()
                || fresh.normalized_schema_digest() != previous.normalized_schema_digest()
                || fresh.selected_provider_plan_digest()
                    != previous.selected_provider_plan_digest())
        {
            return Err(unavailable(
                "a fresh nomination conflicting with its accepted supplier",
            ));
        }
    }
    if rows.len() > 1 && !rows.is_sorted_by_key(|row| row.binding().role()) {
        rows.sort_by_key(|row| row.binding().role());
    }
    Ok(rows)
}

fn lookup_sorted<T: Ord>(slice: &[T], target: &T) -> Option<usize> {
    let first = slice.first()?;
    match first.cmp(target) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return None;
    }
    match slice[last_index].cmp(target) {
        std::cmp::Ordering::Equal => Some(last_index),
        std::cmp::Ordering::Less => None,
        std::cmp::Ordering::Greater => (last_index > 1)
            .then(|| {
                slice[1..last_index]
                    .binary_search(target)
                    .ok()
                    .map(|offset| 1 + offset)
            })
            .flatten(),
    }
}
