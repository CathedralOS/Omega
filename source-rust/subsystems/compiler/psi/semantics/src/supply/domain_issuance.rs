//! Which machines may establish a domain under its checked issuance plan.

use semantic_vocabulary::{BoundaryMachineId, DomainSemanticId, EdgeId, MachineId};
use terminal_psi::{StructuralEstablishmentRoute, TerminalMachine, TerminalModule};

/// The cast has no membership to forward and its machine is outside the
/// domain's checked issuer routes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DeniedEstablishment {
    pub machine: MachineId,
    pub edge: EdgeId,
    pub domain: DomainSemanticId,
}

/// A boundary-trait provider authorization pending `static_contracts::publish`,
/// or a standalone conformance witness proving a single boundary requirement.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PendingBoundaryProvider {
    Candidate {
        boundary: BoundaryMachineId,
        machine: MachineId,
    },
    WitnessedRequirement {
        machine: MachineId,
        declaration: terminal_psi::NominalDeclarationIdentity,
        requirement_identity: terminal_psi::TerminalIdentityIndex,
    },
}

/// Boundary requirements establish membership on the exact completed call.
/// Only guest routes authorize a cast in the body of this machine.
pub(crate) fn excludes_machine(
    module: &TerminalModule,
    machine: &TerminalMachine,
    routes: &[StructuralEstablishmentRoute],
) -> bool {
    excludes_machine_with_providers(module, machine, routes, &[])
}

pub(crate) fn excludes_machine_with_providers(
    module: &TerminalModule,
    machine: &TerminalMachine,
    routes: &[StructuralEstablishmentRoute],
    pending_providers: &[PendingBoundaryProvider],
) -> bool {
    machine.declaration.as_ref().is_some_and(|declaration| {
        routes.iter().all(|route| {
            !issuer_route_authorizes_with_providers(
                module,
                machine,
                Some(declaration),
                route,
                pending_providers,
            )
        })
    })
}

/// Whether `machine`, by its checked declaration, is the callable a route
/// names: the exact machine (or the template a specialization instantiates),
/// or a closed conformance realizing the exact requirement with it.
pub(crate) fn issuer_route_authorizes(
    module: &TerminalModule,
    machine: &TerminalMachine,
    declaration: &terminal_psi::CheckedMachineDeclaration,
    route: &StructuralEstablishmentRoute,
) -> bool {
    issuer_route_authorizes_with_providers(module, machine, Some(declaration), route, &[])
}

pub(crate) fn issuer_route_authorizes_with_providers(
    module: &TerminalModule,
    machine: &TerminalMachine,
    declaration: Option<&terminal_psi::CheckedMachineDeclaration>,
    route: &StructuralEstablishmentRoute,
    pending_providers: &[PendingBoundaryProvider],
) -> bool {
    match route {
        StructuralEstablishmentRoute::ExactMachine {
            declaration: issuer,
            machine_identity,
        } => declaration.is_some_and(|declaration| {
            (module
                .identities
                .text(*machine_identity)
                .zip(module.identities.text(declaration.callable))
                .is_some_and(|(issued, callable)| {
                    issued
                        == terminal_psi::CheckedMachineDeclaration::callable_evidence_identity(
                            callable,
                            declaration
                                .specialization
                                .as_ref()
                                .map(|application| &application.commitment),
                        )
                })
                && issuer.identity() == declaration.semantic_declaration)
                || declaration
                    .specialization
                    .as_ref()
                    .is_some_and(|specialization| {
                        *machine_identity == specialization.template_callable
                            && issuer.identity() == specialization.template_semantic_declaration
                            && module
                                .identities
                                .text(specialization.template_callable)
                                .is_some_and(|identity| !identity.is_empty())
                    })
        }),
        StructuralEstablishmentRoute::CheckedRequirement {
            declaration: issuer,
            requirement_identity,
        } => declaration.is_some_and(|declaration| {
            module
                .proofs
                .closed_conformance_applications
                .iter()
                .any(|application| {
                    application.rows.iter().any(|row| {
                        row.public_requirement_identity == *requirement_identity
                            && row.requirement_declaration == *issuer
                            && (row.realization_callable_identity == Some(declaration.callable)
                                || declaration.specialization.as_ref().is_some_and(|spec| {
                                    row.realization_callable_identity
                                        == Some(spec.template_callable)
                                }))
                            && application.realization_callables.iter().any(|callable| {
                                (callable.source_callable_identity == declaration.callable
                                    || declaration.specialization.as_ref().is_some_and(|spec| {
                                        callable.source_callable_identity == spec.template_callable
                                    }))
                                    && callable.callable
                                        == terminal_psi::TargetMachineCallable::Machine(machine.id)
                            })
                    })
                })
        }),
        StructuralEstablishmentRoute::BoundaryRequirement {
            declaration: issuer,
            requirement_identity,
        } => {
            let boundary_matches = |boundary_id, source_req| {
                module
                    .boundary_machine(boundary_id)
                    .and_then(|boundary| boundary.declaration.as_ref())
                    .is_some_and(|boundary| {
                        let source = &boundary.source;
                        (source.state == *issuer
                            && (source.callable == *requirement_identity
                                || source_req == Some(*requirement_identity)))
                            || source.specialization.as_ref().is_some_and(|spec| {
                                spec.template == *issuer
                                    && spec.template_callable == *requirement_identity
                            })
                    })
            };
            module
                .interfaces
                .provider_candidates
                .iter()
                .any(|candidate| {
                    candidate.candidate == machine.id
                        && boundary_matches(
                            candidate.boundary,
                            Some(candidate.source_requirement_identity),
                        )
                })
                || pending_providers.iter().any(|pending| match pending {
                    PendingBoundaryProvider::Candidate {
                        boundary,
                        machine: candidate,
                    } => *candidate == machine.id && boundary_matches(*boundary, None),
                    PendingBoundaryProvider::WitnessedRequirement {
                        machine: candidate,
                        declaration: witnessed_decl,
                        requirement_identity: witnessed_req,
                    } => {
                        *candidate == machine.id
                            && witnessed_decl == issuer
                            && witnessed_req == requirement_identity
                    }
                })
        }
    }
}
