// Publishes closed conformance realizations for issued domains and pre-extracted conformers.

use crate::Unserved;
use chi_internal::handoff::{IssuedDomain, PreExtractedConformer};
use semantic_vocabulary::MachineId;
use terminal_check_tables::Checked;

fn unsupported(machine: MachineId) -> terminal_check_tables::Refusal {
    Unserved::Contract("runtime contract membership governed by an access policy")
        .at_machine(machine)
}

pub(super) fn publish_conformers(
    conformers: &[PreExtractedConformer],
    module: &mut terminal_psi::TerminalModule,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
    domains: &[IssuedDomain],
) -> Checked<()> {
    for issuer in domains.iter().flat_map(|domain| {
        domain.routes.iter().chain(
            domain
                .readers
                .iter()
                .chain(&domain.writers)
                .flat_map(|rule| &rule.callers),
        )
    }) {
        let Some((owner, schema)) = &issuer.schema else {
            continue;
        };
        for &body in &issuer.bodies {
            publish_realization(
                module,
                identities,
                body,
                &issuer.name,
                owner,
                schema,
                Vec::new(),
            )?;
        }
    }

    for conformer in conformers {
        publish_realization(
            module,
            identities,
            conformer.machine_id,
            &conformer.name,
            &conformer.owner,
            &conformer.schema,
            conformer.arguments.clone(),
        )?;
    }
    Ok(())
}

fn publish_realization(
    module: &mut terminal_psi::TerminalModule,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
    body: MachineId,
    name: &str,
    owner: &str,
    schema: &[u8],
    arguments: Vec<std::sync::Arc<str>>,
) -> Checked<()> {
    use terminal_psi::{ClosedConformanceCallableResult as ResultKind, TerminalMachineResult};
    let requirement = identities.intern(name);
    if module
        .proofs
        .closed_conformance_applications
        .iter()
        .any(|application| {
            application.owner == body
                && application
                    .rows
                    .iter()
                    .any(|row| row.public_requirement_identity == requirement)
        })
    {
        return Ok(());
    }
    let machine = module.machine(body).ok_or_else(|| unsupported(body))?;
    let declaration = machine
        .declaration
        .as_ref()
        .ok_or_else(|| unsupported(body))?;
    let result = match &machine.result {
        TerminalMachineResult::Unit => ResultKind::Unit,
        TerminalMachineResult::Scalar(value) => ResultKind::Scalar(value.scalar_type),
        TerminalMachineResult::Structural(value) => ResultKind::Structural(value.structural_type),
    };
    let trait_identity = identities.intern(owner);
    let identity = terminal_psi::CheckedMachineDeclaration::callable_evidence_identity(
        identities
            .text(declaration.callable)
            .ok_or_else(|| unsupported(body))?,
        declaration
            .specialization
            .as_ref()
            .map(|specialization| &specialization.commitment),
    );
    let callable = identities.intern(&identity);
    let application = crate::declare::direct_application(
        machine,
        identities,
        callable,
        result,
        declaration.semantic_declaration,
        trait_identity,
        terminal_psi::NominalDeclarationIdentity::new(requirement),
        requirement,
        requirement,
        schema.to_vec(),
        Vec::new(),
        arguments,
    );
    module
        .proofs
        .closed_conformance_applications
        .push(application);
    Ok(())
}

// Plain floating-point domains have nominal membership without a predicate.
// Preserve their declaration identity through the same membership tables as
// explicit issuance, with unrestricted introduction only for a plain marker.
