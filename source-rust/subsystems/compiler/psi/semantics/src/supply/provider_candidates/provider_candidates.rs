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
        let has_duplicate_realization = if matching.len() == 1 {
            required_identity_text(
                module,
                module.interfaces.provider_candidates[matching[0]].requirement_identity,
            )?;
            false
        } else if matching.len() == 2 {
            let first = required_identity_text(
                module,
                module.interfaces.provider_candidates[matching[0]].requirement_identity,
            )?;
            let second = required_identity_text(
                module,
                module.interfaces.provider_candidates[matching[1]].requirement_identity,
            )?;
            first == second
        } else if matching.len() > 2 {
            requirements.clear();
            for position in &matching {
                requirements.push(required_identity_text(
                    module,
                    module.interfaces.provider_candidates[*position].requirement_identity,
                )?);
            }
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
            !obligations
                .selecting_declaration
                .as_ref()
                .is_some_and(|declaration| !{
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
            let required_requirement =
                required_identity_text(module, required.requirement_identity)?;
            let count = positions
                .iter()
                .filter(|position| {
                    let candidate = &module.interfaces.provider_candidates[**position];
                    module.identities.text(candidate.requirement_identity)
                        == Some(required_requirement)
                        && (required.candidate_identity.is_absent()
                            || optional_identity_matches(
                                module,
                                candidate.candidate_identity,
                                required.candidate_identity,
                            ))
                        && optional_identity_matches(
                            module,
                            candidate.declaration_application,
                            required.declaration_application,
                        )
                        && optional_identity_matches(
                            module,
                            candidate.receiving_application,
                            required.receiving_application,
                        )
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
        .filter(|text| !text.is_empty())
    else {
        return false;
    };
    surface.receiver_applications.iter().any(|application| {
        let app = surface.identity_text(application.application);
        let name = surface.identity_text(application.trait_name);
        app == service_identity || name == service_identity
    })
}

fn required_identity_text(
    module: &TerminalModule,
    index: TerminalIdentityIndex,
) -> Result<&str, String> {
    module
        .identities
        .text(index)
        .filter(|text| !text.is_empty())
        .ok_or_else(|| "provider candidate contains an unresolved canonical identity".into())
}

fn optional_identity_matches(
    module: &TerminalModule,
    left: TerminalIdentityIndex,
    right: TerminalIdentityIndex,
) -> bool {
    if left.is_absent() || right.is_absent() {
        return left.is_absent() && right.is_absent();
    }
    matches!(
        (module.identities.text(left), module.identities.text(right)),
        (Some(left_text), Some(right_text)) if !left_text.is_empty() && left_text == right_text
    )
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

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        BoundaryCompletion, BoundaryMachineId, BoundaryRequirementKind, MachineId, ServiceId,
    };
    use service_surface::{ServiceMethod, ServiceReceiverApplication};
    use terminal_psi::{
        BoundaryDeclarationRole, BoundaryMachineDeclaration, BoundaryMachineResult,
        NominalDeclarationIdentity, ProviderCandidateConformance, ProviderRefinement,
        ProviderSignature, ServiceDeclaration,
    };

    fn test_surface(trait_name: &str, req_name: &str) -> ServiceSurface {
        let mut surface = ServiceSurface::default();
        let trait_id = surface.identities.intern(trait_name);
        let app_id = surface.identities.intern(&format!("{trait_name}()"));
        let req_id = surface.identities.intern(req_name);
        let empty = surface.identities.intern("");
        surface.trait_name = trait_id;
        surface.receiver_applications = vec![ServiceReceiverApplication {
            application: app_id,
            trait_name: trait_id,
            trait_package_identity: None,
            argument_identities: Vec::new(),
            lifetime_argument_identities: Vec::new(),
            requirement_identities: vec![req_id],
        }];
        surface.methods = vec![ServiceMethod {
            completion: BoundaryCompletion::NormalReturn,
            name: "step".into(),
            requirement_owner: trait_name.into(),
            requirement_owner_package_identity: None,
            requirement_identity: req_id,
            parameter_count: 0,
            parameter_type_identities: Vec::new(),
            declared_type_signature: [0; 32],
            entry_claims: Vec::new(),
            has_result: false,
            result_type_identity: empty,
            result_claims: Vec::new(),
            domain_memberships: Vec::new(),
            service_reach: Vec::new(),
            synchronous_invocations: Vec::new(),
            may_suspend: false,
            may_block: false,
            admitted_same_stack_bytes: 0,
            terminates_guarantee: false,
            termination_premises: Vec::new(),
        }];
        surface
    }

    fn test_boundary(
        id: u64,
        identity: TerminalIdentityIndex,
        owning_service: Option<ServiceId>,
    ) -> BoundaryMachineDeclaration {
        BoundaryMachineDeclaration {
            id: BoundaryMachineId::new(id).unwrap(),
            declaration: None,
            numeric_intrinsic: None,
            role: BoundaryDeclarationRole::Callable,
            kind: BoundaryRequirementKind::Trait,
            completion: BoundaryCompletion::NormalReturn,
            unconditional_termination: false,
            identity,
            owner: NominalDeclarationIdentity::new(identity),
            attachment: None,
            parameter_order: Vec::new(),
            scalar_parameters: Vec::new(),
            crash_routes: Vec::new(),
            structural_parameters: Vec::new(),
            result: BoundaryMachineResult::Unit,
            result_reference_regions: Vec::new(),
            result_lifetimes: None,
            requires: Vec::new(),
            normal_qualifications: Vec::new(),
            scalar_domain_requirements: Vec::new(),
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            scalar_requires: Vec::new(),
            scalar_ensures: Vec::new(),
            reference_outputs: Vec::new(),
            program_local_root_introductions: Vec::new(),
            content_guarantees: Vec::new(),
            fixed_service_reach: Vec::new(),
            service_reach_is_installation_bound: false,
            owning_service,
            published_service_ceiling: Vec::new(),
            published_synchronous_entries: Vec::new(),
        }
    }

    #[test]
    fn boundary_slot_belongs_to_surface_fails_closed_on_dangling_owning_service() {
        let surface = test_surface("Svc", "Svc::step");
        let boundary = BoundaryMachineId::new(1).unwrap();
        let dangling_service = ServiceId::new(9).unwrap();
        let valid_service = ServiceId::new(1).unwrap();

        let mut module = TerminalModule::declarations();
        module.identities = vec![String::new(), "Svc::step".into(), "Svc".into()].into();
        module.interfaces.boundary_machines = vec![test_boundary(
            1,
            TerminalIdentityIndex(1),
            Some(dangling_service),
        )];
        assert!(!boundary_slot_belongs_to_surface(
            &surface, &module, boundary
        ));

        // Service exists, but points to an absent identity slot -> still fails closed.
        module.interfaces.services = vec![ServiceDeclaration {
            id: dangling_service,
            identity: TerminalIdentityIndex::ABSENT,
            parents: Vec::new(),
        }];
        assert!(!boundary_slot_belongs_to_surface(
            &surface, &module, boundary
        ));

        // Matching resolved service identity succeeds.
        module.interfaces.services.push(ServiceDeclaration {
            id: valid_service,
            identity: TerminalIdentityIndex(2),
            parents: Vec::new(),
        });
        module.interfaces.boundary_machines[0].owning_service = Some(valid_service);
        assert!(boundary_slot_belongs_to_surface(
            &surface, &module, boundary
        ));
    }

    #[test]
    fn selected_candidate_positions_rejects_duplicate_text_and_absent_requirement() {
        let surface = test_surface("Svc", "Svc::step");
        let make_candidate = |boundary: u64, req_idx: u32| ProviderCandidateConformance {
            boundary: BoundaryMachineId::new(boundary).unwrap(),
            requirement_identity: TerminalIdentityIndex(req_idx),
            source_requirement_identity: TerminalIdentityIndex(1),
            declaration_application: TerminalIdentityIndex::ABSENT,
            receiving_application: TerminalIdentityIndex::ABSENT,
            receiving_region_arguments: Vec::new(),
            provider_identity: TerminalIdentityIndex(2),
            provider_declaration: NominalDeclarationIdentity::new(TerminalIdentityIndex(3)),
            candidate_identity: TerminalIdentityIndex(4),
            source_candidate_identity: TerminalIdentityIndex(4),
            source_candidate_package_identity: None,
            candidate: MachineId::new(1).unwrap(),
            signature: ProviderSignature::empty(),
            refinement: ProviderRefinement::empty(),
        };

        // Two candidates share the same canonical requirement text at distinct identity indices.
        let mut module = TerminalModule::declarations();
        module.identities = vec![
            String::new(),
            "Svc::step".into(),
            "Prov".into(),
            "ProvDecl".into(),
            "Prov::step".into(),
            "Svc::step".into(),
        ]
        .into();
        module.interfaces.provider_candidates = vec![make_candidate(1, 1), make_candidate(2, 5)];
        let row = CheckedProviderRow {
            requirement: "Svc::step",
            declared_requirement: "Svc::step",
            machine: "Prov::step",
            machine_package: None,
        };
        let error = selected_candidate_positions(
            CheckedProviderQuery {
                name: "test-plan",
                declaration: "ProvDecl",
                provider: "Prov",
                surface: &surface,
                rows: std::slice::from_ref(&row),
            },
            &module,
        )
        .unwrap_err();
        assert!(
            error.contains("duplicate canonical realizations"),
            "{error}"
        );

        // Single candidate with absent requirement identity is rejected.
        module.interfaces.provider_candidates = vec![make_candidate(1, 0)];
        let error = selected_candidate_positions(
            CheckedProviderQuery {
                name: "test-plan",
                declaration: "ProvDecl",
                provider: "Prov",
                surface: &surface,
                rows: std::slice::from_ref(&row),
            },
            &module,
        )
        .unwrap_err();
        assert!(error.contains("unresolved canonical identity"), "{error}");
    }
}
