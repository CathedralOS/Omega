//! Form each public conservation law against its own structural parameters and normal result.

use super::structural_path;
use crate::canonical_static_projection;
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, ContentConservation, ContentPlaceVersion, MachineId, PlaceId,
    Proposition, StructuralDomainId, StructuralTypeId,
};
use terminal_psi::{
    BoundaryContentGuarantee, BoundaryMachineDeclaration, BoundaryMachineResult, MachineContract,
    RuntimeDomainMembership, StructuralParameterDeclaration, StructuralPathQualification,
    StructuralPathSegment, TerminalModule,
};

#[derive(Clone, Copy)]
struct Subject<'a> {
    place: PlaceId,
    carrier: StructuralTypeId,
    whole: &'a [StructuralDomainId],
    projected: &'a [StructuralPathQualification],
    additional: &'a [StructuralPathQualification],
}

struct Header<'a> {
    candidate: Option<MachineId>,
    allow_pre_publication_boundary: bool,
    inputs: &'a [StructuralParameterDeclaration],
    result: Option<Subject<'a>>,
    normal_memberships: &'a [RuntimeDomainMembership],
}

fn boundary_has_result_domain(
    boundary: &BoundaryMachineDeclaration,
    path: &[StructuralPathSegment],
    canonical: &[CanonicalStructuralPathSegment],
    domain: StructuralDomainId,
) -> bool {
    let BoundaryMachineResult::Structural(result) = &boundary.result else {
        return false;
    };
    let Some((result_place, _)) = boundary.structural_contract_result() else {
        return false;
    };
    let declared = path.is_empty() && result.qualifications.contains(&domain)
        || result.projected_qualifications.iter().any(|qualification| {
            qualification.domain == domain
                && StructuralPathQualification::selected_suffix(&qualification.path, path)
                    == Some(&[])
        });
    let promised = boundary
        .membership_ensures
        .contains(&RuntimeDomainMembership::Structural {
            root: result_place,
            version: ContentPlaceVersion::Current,
            domain,
            path: canonical.to_vec(),
        });
    declared || promised
}

fn boundary_route_authorizes_result(
    module: &TerminalModule,
    machine: MachineId,
    path: &[StructuralPathSegment],
    domain: StructuralDomainId,
) -> bool {
    if !path.is_empty() {
        return false;
    }
    let Some(declared_domain) = module.structural_domain(domain) else {
        return false;
    };
    let Some(routes) = &declared_domain.establishment_routes else {
        return false;
    };
    let Some(body) = module.machine(machine) else {
        return false;
    };
    routes.iter().any(|route| {
        let terminal_psi::StructuralEstablishmentRoute::BoundaryRequirement {
            declaration: issuer,
            requirement_identity,
        } = route
        else {
            return false;
        };
        if let Some(declaration) = body.declaration.as_ref() {
            return crate::domain_issuance::issuer_route_authorizes(
                module,
                body,
                declaration,
                route,
            );
        }
        // A synthetic conformance-witness entry machine (`declaration: None`)
        // wraps the boundary requirement whose provider implementation is
        // recorded in `closed_conformance_applications`.
        module.entry == Some(terminal_psi::TargetMachineCallable::Machine(machine))
            && module
                .proofs
                .closed_conformance_applications
                .iter()
                .any(|application| {
                    application.rows.iter().any(|row| {
                        row.public_requirement_identity == *requirement_identity
                            && row.requirement_declaration == *issuer
                    })
                })
    })
}

fn any_boundary_route_issues_result(
    module: &TerminalModule,
    path: &[StructuralPathSegment],
    domain: StructuralDomainId,
) -> bool {
    path.is_empty()
        && module
            .structural_domain(domain)
            .and_then(|declared| declared.establishment_routes.as_ref())
            .is_some_and(|routes| {
                routes.iter().any(|route| {
                    matches!(
                        route,
                        terminal_psi::StructuralEstablishmentRoute::BoundaryRequirement { .. }
                    )
                })
            })
}

/// Whether `machine` is a provider candidate (or isolated conformance witness)
/// whose boundary requirement declares, promises, or issues `domain` at `path`
/// (`canonical`) on its normal result.
pub(crate) fn boundary_promises_result(
    module: &TerminalModule,
    machine: MachineId,
    path: &[StructuralPathSegment],
    canonical: &[CanonicalStructuralPathSegment],
    domain: StructuralDomainId,
) -> bool {
    module
        .interfaces
        .provider_candidates
        .iter()
        .filter(|candidate| candidate.candidate == machine)
        .filter_map(|candidate| module.boundary_machine(candidate.boundary))
        .any(|boundary| boundary_has_result_domain(boundary, path, canonical, domain))
        || boundary_route_authorizes_result(module, machine, path, domain)
}

/// Whether any boundary requirement in `module` declares, promises, or issues
/// `domain` at `path` (`canonical`) on its normal result. Used only in
/// pre-publication checks before `provider_candidates` and
/// `closed_conformance_applications` are finalized; `formation::module` and
/// post-publication verification enforce exact candidate/witness membership.
pub(crate) fn any_boundary_promises_result(
    module: &TerminalModule,
    path: &[StructuralPathSegment],
    canonical: &[CanonicalStructuralPathSegment],
    domain: StructuralDomainId,
) -> bool {
    module
        .interfaces
        .boundary_machines
        .iter()
        .any(|boundary| boundary_has_result_domain(boundary, path, canonical, domain))
        || any_boundary_route_issues_result(module, path, domain)
}

fn collect_boundary_result_paths(
    boundary: &BoundaryMachineDeclaration,
    result_carrier: StructuralTypeId,
    domain: StructuralDomainId,
    paths: &mut Vec<Vec<StructuralPathSegment>>,
) {
    let BoundaryMachineResult::Structural(result) = &boundary.result else {
        return;
    };
    if result.structural_type != result_carrier {
        return;
    }
    let Some((result_place, _)) = boundary.structural_contract_result() else {
        return;
    };
    if result.qualifications.contains(&domain)
        || boundary.membership_ensures.iter().any(|fact| {
            matches!(
                fact,
                RuntimeDomainMembership::Structural {
                    root,
                    path,
                    version: ContentPlaceVersion::Current,
                    domain: id,
                } if *root == result_place && *id == domain && path.is_empty()
            )
        })
    {
        paths.push(Vec::new());
    }
    for qualification in &result.projected_qualifications {
        if qualification.domain == domain {
            paths.push(qualification.path.clone());
        }
    }
}

/// Collect any result paths where a boundary requirement implemented by
/// `machine` declares, promises, or issues `domain` on its normal result.
pub(crate) fn boundary_promised_result_paths(
    module: &TerminalModule,
    machine: MachineId,
    result_carrier: StructuralTypeId,
    domain: StructuralDomainId,
) -> Vec<Vec<StructuralPathSegment>> {
    let mut paths = Vec::new();
    for candidate in module
        .interfaces
        .provider_candidates
        .iter()
        .filter(|candidate| candidate.candidate == machine)
    {
        if let Some(boundary) = module.boundary_machine(candidate.boundary) {
            collect_boundary_result_paths(boundary, result_carrier, domain, &mut paths);
        }
    }
    if module
        .structural_domain(domain)
        .is_some_and(|declared| declared.carrier == result_carrier)
        && boundary_route_authorizes_result(module, machine, &[], domain)
    {
        paths.push(Vec::new());
    }
    paths
}

/// Collect any result paths where any boundary requirement in `module` declares,
/// promises, or issues `domain` on its normal result. Used only during
/// pre-publication discharge before `provider_candidates` and
/// `closed_conformance_applications` are finalized; `formation::module` and
/// post-publication verification enforce exact candidate/witness membership.
pub(crate) fn any_boundary_promised_result_paths(
    module: &TerminalModule,
    result_carrier: StructuralTypeId,
    domain: StructuralDomainId,
) -> Vec<Vec<StructuralPathSegment>> {
    let mut paths = Vec::new();
    for boundary in &module.interfaces.boundary_machines {
        collect_boundary_result_paths(boundary, result_carrier, domain, &mut paths);
    }
    if module
        .structural_domain(domain)
        .is_some_and(|declared| declared.carrier == result_carrier)
        && any_boundary_route_issues_result(module, &[], domain)
    {
        paths.push(Vec::new());
    }
    paths
}

pub fn contract(module: &TerminalModule, contract: &MachineContract) -> Result<(), &'static str> {
    let candidate = module
        .machines
        .iter()
        .find(|machine| std::ptr::eq(&machine.contract, contract))
        .map(|machine| machine.id);
    check_contract(module, candidate, contract, false)
}

pub(crate) fn contract_for_body(
    module: &TerminalModule,
    machine: &terminal_psi::TerminalMachine,
) -> Result<(), &'static str> {
    check_contract(
        module,
        Some(machine.id),
        &machine.contract,
        module.interfaces.provider_candidates.is_empty(),
    )
}

fn check_contract(
    module: &TerminalModule,
    candidate: Option<MachineId>,
    contract: &MachineContract,
    allow_pre_publication_boundary: bool,
) -> Result<(), &'static str> {
    let header = Header {
        candidate,
        allow_pre_publication_boundary,
        inputs: &contract.structural_parameters,
        result: contract.result.structural().map(|result| Subject {
            place: result.place,
            carrier: result.structural_type,
            whole: &result.qualifications,
            projected: &result.projected_qualifications,
            additional: &[],
        }),
        normal_memberships: &contract.membership_ensures,
    };
    for clause in &contract.ensures {
        if let Proposition::ContentConservation(law) = &clause.proposition {
            header.form(module, law)?;
        }
    }
    Ok(())
}

pub fn boundary(
    module: &TerminalModule,
    boundary: &BoundaryMachineDeclaration,
) -> Result<(), &'static str> {
    let result = match (&boundary.result, boundary.structural_contract_result()) {
        (BoundaryMachineResult::Structural(result), Some((place, carrier))) => Some(Subject {
            place,
            carrier,
            whole: &result.qualifications,
            projected: &result.projected_qualifications,
            additional: &[],
        }),
        _ => None,
    };
    let header = Header {
        candidate: None,
        allow_pre_publication_boundary: false,
        inputs: &boundary.structural_parameters,
        result,
        normal_memberships: &boundary.membership_ensures,
    };
    for guarantee in &boundary.content_guarantees {
        let BoundaryContentGuarantee::Conservation(guarantee) = guarantee else {
            continue;
        };
        let law = &guarantee.conservation;
        header.form(module, law)?;
        let expected = terminal_psi::ContentConservationGuarantee::from_declaration(
            law,
            header.inputs,
            header.result.map(|subject| subject.place),
        )?;
        if *guarantee != expected {
            return Err(
                "boundary conservation report differs from its declared input and result places",
            );
        }
    }
    Ok(())
}

impl<'a> Header<'a> {
    fn subject(
        &self,
        place: PlaceId,
        revision: ContentPlaceVersion,
    ) -> Result<Subject<'a>, &'static str> {
        match revision {
            ContentPlaceVersion::Current => self
                .result
                .filter(|result| result.place == place)
                .ok_or("normal content output must observe the declared structural result"),
            ContentPlaceVersion::Entry => {
                let input = StructuralParameterDeclaration::find_by_place(self.inputs, place)
                    .ok_or("entry content must observe a declared structural parameter")?;
                Ok(Subject {
                    place,
                    carrier: input.structural_type,
                    whole: &input.qualifications,
                    projected: &input.projected_qualifications,
                    additional: &input.additional_input_qualifications,
                })
            }
        }
    }

    fn form(&self, module: &TerminalModule, law: &ContentConservation) -> Result<(), &'static str> {
        let types = &module.types.structural_types;
        law.try_for_each_projection(|projection, subject| {
            let root = self.subject(subject.root, subject.version)?;
            let path = structural_path(
                types.iter(),
                &module.identities,
                root.carrier,
                &subject.segments,
            )
            .ok_or("content projection lost its declared structural path")?;
            let (canonical, tip) = canonical_static_projection(types.iter(), root.carrier, &path)
                .ok_or(
                "content projection needs an exact static path within its declared carrier",
            )?;
            let owner = module.types.structural_domains.iter().find(|domain| {
                let Some(declared) = &domain.content_projection else {return false};
                domain.carrier == tip.id && declared.identity == projection && &declared.algebra == law.algebra()
            }).ok_or("content guarantee requires the owner's declared projection and algebra on the observed carrier")?;
            let declared = path.is_empty() && root.whole.contains(&owner.id)
                || root
                    .projected
                    .iter()
                    .chain(root.additional)
                    .any(|qualification| {
                        qualification.domain == owner.id
                            && StructuralPathQualification::selected_suffix(
                                &qualification.path,
                                &path,
                            ) == Some(&[])
                    });
            let promised = subject.version == ContentPlaceVersion::Current
                && (self
                    .normal_memberships
                    .contains(&RuntimeDomainMembership::Structural {
                        root: root.place,
                        version: ContentPlaceVersion::Current,
                        domain: owner.id,
                        path: canonical.clone(),
                    })
                    || self.candidate.is_some_and(|machine| {
                        boundary_promises_result(module, machine, &path, &canonical, owner.id)
                    })
                    || (self.allow_pre_publication_boundary
                        && any_boundary_promises_result(module, &path, &canonical, owner.id)));
            if !(declared || promised) {
                return Err(
                    "content projection requires this exact qualification on its observed place",
                );
            }
            Ok(())
        })
    }
}
