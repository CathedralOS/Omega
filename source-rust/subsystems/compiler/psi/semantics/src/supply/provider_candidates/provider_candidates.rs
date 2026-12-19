// Joins a chosen logical provider query to its exact indices in
// `module.interfaces.provider_candidates` and verifies that every retained
// closed instance obligation resolves to exactly one candidate.
//
// `selected_candidate_positions` matches each `CheckedProviderRow` by owner
// declaration, provider identity, package identity, receiving application, and
// owning service surface, rejecting duplicate canonical realizations for the
// same requirement. When a query asks for multiple rows we build sorted
// lookup indices over `provider_candidates` and `provider_instance_requirements`
// once; single-row queries scan directly to avoid allocating and sorting.
//
// Scope boundary: source settlement and native admission share this
// declaration-level query; no calling convention, ABI layout, or native
// instruction participates in the match.

pub mod conservation;

use semantic_vocabulary::PackageKeyIdentity;
use service_surface::ServiceSurface;
use terminal_psi::{TerminalIdentityIndex, TerminalModule};

pub struct CheckedProviderRow<'a> {
    pub requirement: &'a str, // Canonical source requirement identity to match.
    pub declared_requirement: &'a str, // Requirement identity on the service surface for receiver matching.
    pub machine: &'a str,              // Canonical source candidate callable identity.
    pub machine_package: Option<PackageKeyIdentity>,
}

pub struct CheckedProviderQuery<'a> {
    pub name: &'a str,        // Diagnostic plan name (e.g. from `satisfies_plan_name`).
    pub declaration: &'a str, // Canonical selecting declaration identity; must be non-empty.
    pub provider: &'a str,    // Canonical provider identity.
    pub surface: &'a ServiceSurface,
    pub rows: &'a [CheckedProviderRow<'a>],
}

/// One position list per requested row, in the request's order. Every match
/// retains its full application, package and region coordinates.
pub fn selected_candidate_positions(
    query: CheckedProviderQuery<'_>,
    module: &TerminalModule,
) -> Result<Vec<Vec<usize>>, String> {
    let owner = (!query.declaration.is_empty())
        .then_some(query.declaration)
        .ok_or("checked provider plan has no exact selecting declaration")?;
    let candidate_matches_details = |position: usize, row: &CheckedProviderRow<'_>| {
        let candidate = &module.interfaces.provider_candidates[position];
        module
            .identities
            .text(candidate.provider_declaration.identity())
            == Some(owner)
            && module.identities.text(candidate.provider_identity) == Some(query.provider)
            && receiving_application_matches(
                query.surface,
                row.declared_requirement,
                module,
                candidate.declaration_application,
            )
            && boundary_slot_belongs_to_surface(query.surface, module, candidate.boundary)
    };
    let candidate_matches = |position: usize, row: &CheckedProviderRow<'_>| {
        module.interfaces.provider_candidates[position].source_candidate_package_identity
            == row.machine_package
            && candidate_matches_details(position, row)
    };
    let candidate_index = (query.rows.len() > 1).then(|| {
        let mut index = module
            .interfaces
            .provider_candidates
            .iter()
            .enumerate()
            .filter_map(|(position, candidate)| {
                let requirement = module
                    .identities
                    .text(candidate.source_requirement_identity)?;
                let machine = module
                    .identities
                    .text(candidate.source_candidate_identity)?;
                Some(((requirement, machine), position))
            })
            .collect::<Vec<_>>();
        if index.len() > 1 && !index.is_sorted() {
            index.sort_unstable();
        }
        index
    });
    let mut selections = Vec::with_capacity(query.rows.len());
    let mut requirements = Vec::new();
    for row in query.rows {
        let requirement = row.requirement;
        let matching = if let Some(candidate_index) = &candidate_index {
            let key = (requirement, row.machine);
            let first = candidate_index.partition_point(|(entry, _)| *entry < key);
            candidate_index[first..]
                .iter()
                .take_while(|(entry, _)| *entry == key)
                .map(|(_, position)| *position)
                .filter(|&position| candidate_matches(position, row))
                .collect::<Vec<_>>()
        } else {
            module
                .interfaces
                .provider_candidates
                .iter()
                .enumerate()
                .filter_map(|(position, candidate)| {
                    (candidate.source_candidate_package_identity == row.machine_package
                        && module
                            .identities
                            .text(candidate.source_requirement_identity)
                            == Some(requirement)
                        && module.identities.text(candidate.source_candidate_identity)
                            == Some(row.machine)
                        && candidate_matches_details(position, row))
                    .then_some(position)
                })
                .collect::<Vec<_>>()
        };
        let has_duplicate_realization = if matching.len() == 2 {
            module.interfaces.provider_candidates[matching[0]].requirement_identity
                == module.interfaces.provider_candidates[matching[1]].requirement_identity
        } else if matching.len() > 2 {
            requirements.clear();
            requirements.extend(matching.iter().map(|position| {
                module.interfaces.provider_candidates[*position].requirement_identity
            }));
            if !requirements.is_sorted() {
                requirements.sort_unstable();
            }
            requirements.windows(2).any(|pair| pair[0] == pair[1])
        } else {
            false
        };
        if has_duplicate_realization {
            return Err(format!(
                "selected provider requirement `{requirement}` has duplicate canonical realizations: {:?}",
                matching
                    .iter()
                    .map(|position| &module.interfaces.provider_candidates[*position])
                    .map(|candidate| (
                        candidate.candidate,
                        module.identities.text(candidate.candidate_identity),
                        module
                            .machine(candidate.candidate)
                            .and_then(|machine| machine.declaration.as_ref())
                            .and_then(|declaration| module
                                .identities
                                .text(declaration.semantic_declaration)),
                        module.identities.text(candidate.receiving_application),
                    ))
                    .collect::<Vec<_>>()
            ));
        }
        selections.push(matching);
    }
    let has_obligations = !module.interfaces.provider_instance_requirements.is_empty();
    let obligation_index = (has_obligations && query.rows.len() > 1).then(|| {
        let mut index = module
            .interfaces
            .provider_instance_requirements
            .iter()
            .enumerate()
            .filter_map(|(position, obligations)| {
                let template = module.identities.text(obligations.template)?;
                Some(((obligations.package, template), position))
            })
            .collect::<Vec<_>>();
        if index.len() > 1 && !index.is_sorted() {
            index.sort_unstable();
        }
        index
    });
    let check_obligation = |row: &CheckedProviderRow<'_>,
                            positions: &[usize],
                            obligations: &terminal_psi::ProviderInstanceRequirements|
     -> Result<(), String> {
        let matches_selector =
            obligations
                .selecting_declaration
                .as_ref()
                .is_none_or(|declaration| {
                    module.identities.text(declaration.identity()) == Some(owner)
                        && module
                            .identities
                            .text(obligations.source_candidate_identity)
                            == Some(row.machine)
                });
        if !matches_selector {
            return Ok(());
        }
        for required in &obligations.required_instances {
            if !receiving_application_matches(
                query.surface,
                row.declared_requirement,
                module,
                required.declaration_application,
            ) {
                continue;
            }
            let count = positions
                .iter()
                .filter(|position| {
                    let candidate = &module.interfaces.provider_candidates[**position];
                    candidate.requirement_identity == required.requirement_identity
                        && (required.candidate_identity.is_absent()
                            || candidate.candidate_identity == required.candidate_identity)
                        && candidate.declaration_application == required.declaration_application
                        && candidate.receiving_application == required.receiving_application
                        && candidate.receiving_region_arguments
                            == required.receiving_region_arguments
                })
                .count();
            if count != 1 {
                return Err(format!(
                    "selected provider plan `{}` resolves retained closed requirement `{}` to {count} canonical provider instances; exactly one must serve it",
                    query.name,
                    module
                        .identities
                        .text(required.requirement_identity)
                        .unwrap_or("<unknown requirement>"),
                ));
            }
        }
        Ok(())
    };
    for (row, positions) in query.rows.iter().zip(&selections) {
        let requirement = row.requirement;
        let method = query
            .surface
            .methods
            .iter()
            .find(|method| query.surface.identity_text(method.requirement_identity) == requirement)
            .ok_or("selected provider row lost its exact requirement declaration")?;
        if !has_obligations {
            continue;
        }
        if let Some(obligation_index) = &obligation_index {
            let key = (method.requirement_owner_package_identity, requirement);
            let first = obligation_index.partition_point(|(entry, _)| *entry < key);
            for (_, position) in obligation_index[first..]
                .iter()
                .take_while(|(entry, _)| *entry == key)
            {
                check_obligation(
                    row,
                    positions,
                    &module.interfaces.provider_instance_requirements[*position],
                )?;
            }
        } else {
            for obligations in &module.interfaces.provider_instance_requirements {
                if obligations.package == method.requirement_owner_package_identity
                    && module.identities.text(obligations.template) == Some(requirement)
                {
                    check_obligation(row, positions, obligations)?;
                }
            }
        }
    }
    Ok(selections)
}

pub(crate) fn boundary_slot_belongs_to_surface(
    surface: &ServiceSurface,
    module: &TerminalModule,
    boundary: semantic_vocabulary::BoundaryMachineId,
) -> bool {
    if surface.receiver_applications.is_empty() {
        return true;
    }
    let Some(service_id) = module
        .boundary_machine(boundary)
        .and_then(|declaration| declaration.owning_service)
    else {
        return true;
    };
    let Some(service_identity) = module
        .service(service_id)
        .and_then(|service| module.identities.text(service.identity))
    else {
        return true;
    };
    surface.receiver_applications.iter().any(|application| {
        let app = surface.identity_text(application.application);
        let name = surface.identity_text(application.trait_name);
        app == service_identity || name == service_identity
    })
}

fn receiving_application_matches(
    surface: &ServiceSurface,
    requirement: &str,
    module: &TerminalModule,
    receiving_application: TerminalIdentityIndex,
) -> bool {
    let receiving = if receiving_application == TerminalIdentityIndex::default() {
        None
    } else {
        let Some(receiving) = module.identities.text(receiving_application) else {
            return false;
        };
        Some(receiving)
    };
    surface.matches_receiving_application(requirement, receiving)
}
