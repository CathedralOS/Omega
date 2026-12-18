// Support module for `supply`: determines whether a machine's checked
// declaration or closed conformance authorizes establishing a domain under its
// declared issuer routes.

use semantic_vocabulary::{DomainSemanticId, EdgeId, MachineId};
use terminal_psi::{StructuralEstablishmentRoute, TerminalMachine, TerminalModule};

/// The cast has no membership to forward and its machine is outside the
/// domain's checked issuer routes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DeniedEstablishment {
    pub machine: MachineId,
    pub edge: EdgeId,
    pub domain: DomainSemanticId,
}

/// Check whether any declared route authorizes this body, including a checked
/// implementation of the exact boundary requirement.
pub(crate) fn excludes_machine(
    module: &TerminalModule,
    machine: &TerminalMachine,
    routes: &[StructuralEstablishmentRoute],
) -> bool {
    machine.declaration.as_ref().is_some_and(|declaration| {
        routes
            .iter()
            .all(|route| !issuer_route_authorizes(module, machine, declaration, route))
    })
}

fn closed_conformance_authorizes(
    module: &TerminalModule,
    machine: &TerminalMachine,
    declaration: &terminal_psi::CheckedMachineDeclaration,
    issuer: &terminal_psi::NominalDeclarationIdentity,
    requirement_identity: terminal_psi::TerminalIdentityIndex,
) -> bool {
    module
        .proofs
        .closed_conformance_applications
        .iter()
        .any(|application| {
            application.rows.iter().any(|row| {
                row.public_requirement_identity == requirement_identity
                    && row.requirement_declaration == *issuer
                    && row.realization_callable_identity == Some(declaration.callable)
            }) && application.realization_callables.iter().any(|callable| {
                callable.source_callable_identity == declaration.callable
                    && callable.callable == terminal_psi::TargetMachineCallable::Machine(machine.id)
            })
        })
}

fn exact_machine_authorizes(
    identities: &terminal_psi::TerminalIdentityTable,
    declaration: &terminal_psi::CheckedMachineDeclaration,
    issuer: terminal_psi::TerminalIdentityIndex,
    target: terminal_psi::TerminalIdentityIndex,
) -> bool {
    let direct = issuer == declaration.semantic_declaration;
    let template = declaration
        .specialization
        .as_ref()
        .is_some_and(|specialization| {
            issuer == specialization.template_semantic_declaration
                && target == specialization.template_callable
        });
    if !direct && !template {
        return false;
    }
    let Some(issued) = identities.text(target).filter(|text| !text.is_empty()) else {
        return false;
    };
    if template || (declaration.specialization.is_none() && target == declaration.callable) {
        return true;
    }
    let Some(callable) = identities
        .text(declaration.callable)
        .filter(|text| !text.is_empty())
    else {
        return false;
    };
    // Plain callables already carry their evidence text. Imported tables
    // can store that text at a different index.
    let Some(specialization) = &declaration.specialization else {
        return issued == callable;
    };
    issued
        == terminal_psi::CheckedMachineDeclaration::callable_evidence_identity(
            callable,
            Some(&specialization.commitment),
        )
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
    // Slot zero has an empty string in the identity table. Its presence
    // in storage does not make it a declaration or callable.
    if route.identity().is_absent()
        || route.declaration().identity().is_absent()
        || declaration.callable.is_absent()
    {
        return false;
    }
    match route {
        StructuralEstablishmentRoute::ExactMachine {
            declaration: issuer,
            machine_identity,
        } => exact_machine_authorizes(
            &module.identities,
            declaration,
            issuer.identity(),
            *machine_identity,
        ),
        StructuralEstablishmentRoute::CheckedRequirement {
            declaration: issuer,
            requirement_identity,
        } => closed_conformance_authorizes(
            module,
            machine,
            declaration,
            issuer,
            *requirement_identity,
        ),
        StructuralEstablishmentRoute::BoundaryRequirement {
            declaration: issuer,
            requirement_identity,
        } => {
            module
                .interfaces
                .provider_candidates
                .iter()
                .any(|candidate| {
                    candidate.candidate == machine.id
                        && (candidate.source_requirement_identity == *requirement_identity
                            || module
                                .boundary_machine(candidate.boundary)
                                .and_then(|boundary| boundary.declaration.as_ref())
                                .is_some_and(|boundary_decl| {
                                    let same_direct = boundary_decl.source.state == *issuer
                                        && boundary_decl.source.callable == *requirement_identity;
                                    let same_specialized =
                                        boundary_decl.source.specialization.as_ref().is_some_and(
                                            |spec| spec.template_callable == *requirement_identity,
                                        );
                                    same_direct || same_specialized
                                }))
                })
                || closed_conformance_authorizes(
                    module,
                    machine,
                    declaration,
                    issuer,
                    *requirement_identity,
                )
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use terminal_psi::{
        CheckedMachineDeclaration, CheckedMachineSpecialization, NominalDeclarationIdentity,
        TerminalIdentityIndex, TerminalIdentityTableBuilder,
    };

    fn exact(
        issuer: TerminalIdentityIndex,
        target: TerminalIdentityIndex,
    ) -> StructuralEstablishmentRoute {
        StructuralEstablishmentRoute::ExactMachine {
            declaration: NominalDeclarationIdentity::new(issuer),
            machine_identity: target,
        }
    }

    fn declared_machine(
        issuer: TerminalIdentityIndex,
        callable: TerminalIdentityIndex,
    ) -> TerminalMachine {
        let mut machine = crate::module_analyses::tests::machine(1, Vec::new());
        machine.declaration = Some(CheckedMachineDeclaration {
            crypto_round: None,
            machine: NominalDeclarationIdentity::new(issuer),
            state: NominalDeclarationIdentity::new(issuer),
            semantic_declaration: issuer,
            parameter_types: Vec::new(),
            callable,
            result_type: TerminalIdentityIndex::ABSENT,
            contract: [1; 32],
            published_may_suspend: false,
            published_may_block: false,
            specialization: None,
        });
        machine
    }

    #[test]
    fn absent_handles_do_not_authorize_a_route() {
        let mut identities = TerminalIdentityTableBuilder::default();
        let issuer = identities.intern("issuer");
        let callable = identities.intern("callable");
        let absent = TerminalIdentityIndex::ABSENT;
        let mut module = TerminalModule::for_entry(MachineId::new(1).unwrap());
        module.identities = identities.build();
        let missing_target = declared_machine(issuer, absent);
        assert!(excludes_machine(
            &module,
            &missing_target,
            &[exact(issuer, absent)]
        ));
        let missing_issuer = declared_machine(absent, callable);
        assert!(excludes_machine(
            &module,
            &missing_issuer,
            &[exact(absent, callable)]
        ));
        let machine = declared_machine(issuer, callable);
        assert!(!excludes_machine(
            &module,
            &machine,
            &[exact(issuer, absent), exact(issuer, callable)]
        ));
        assert!(excludes_machine(
            &module,
            &machine,
            &[exact(issuer, issuer)]
        ));
        let unknown = TerminalIdentityIndex(99);
        assert!(excludes_machine(
            &module,
            &declared_machine(issuer, unknown),
            &[exact(issuer, unknown)]
        ));
    }

    #[test]
    fn plain_machine_accepts_equal_text_at_another_index() {
        let issuer = TerminalIdentityIndex(1);
        let machine = declared_machine(issuer, TerminalIdentityIndex(2));
        let mut module = TerminalModule::for_entry(machine.id);
        module.identities = vec![
            String::new(),
            "issuer".into(),
            "callable".into(),
            "callable".into(),
        ]
        .into();
        let alias = exact(issuer, TerminalIdentityIndex(3));
        assert!(!excludes_machine(&module, &machine, &[alias]));
    }

    #[test]
    fn specialization_accepts_its_evidence_or_template() {
        let mut identities = TerminalIdentityTableBuilder::default();
        let issuer = identities.intern("issuer");
        let callable = identities.intern("specialized");
        let template = identities.intern("template");
        let template_callable = identities.intern("template-callable");
        let commitment = [7; 32];
        let evidence = identities.intern(&CheckedMachineDeclaration::callable_evidence_identity(
            "specialized",
            Some(&commitment),
        ));
        let mut machine = declared_machine(issuer, callable);
        machine.declaration.as_mut().unwrap().specialization = Some(CheckedMachineSpecialization {
            capture: None,
            template: NominalDeclarationIdentity::new(template),
            template_entry: NominalDeclarationIdentity::new(template),
            template_callable,
            template_semantic_declaration: template,
            commitment,
        });
        let mut module = TerminalModule::for_entry(machine.id);
        module.identities = identities.build();
        let denied = |issuer, target| excludes_machine(&module, &machine, &[exact(issuer, target)]);
        assert!(!denied(issuer, evidence));
        assert!(!denied(template, template_callable));
        assert!(denied(issuer, callable));
        assert!(denied(issuer, template_callable));
    }
}
