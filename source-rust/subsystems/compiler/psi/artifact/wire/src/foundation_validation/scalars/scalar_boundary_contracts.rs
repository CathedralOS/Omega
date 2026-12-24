// Validates scalar domain qualifications on boundary machine declarations, boundary call
// arguments, and provider candidates.

use super::super::{CodecError, TerminalMachine, TerminalModule, malformed};
use semantic_vocabulary::{ScalarDomainId, ScalarQualificationSetId, ValueId};
use terminal_psi::{BoundaryMachineDeclaration, ValueDeclaration};

fn domains(
    module: &TerminalModule,
    set: ScalarQualificationSetId,
) -> Result<&[ScalarDomainId], CodecError> {
    super::super::qualification_domains(module, set).ok_or(
        CodecError::MalformedStructuralFoundation(
            "boundary scalar value names an absent qualification set",
        ),
    )
}

pub(crate) fn validate_declarations(module: &TerminalModule) -> Result<(), CodecError> {
    for result in module
        .interfaces
        .boundary_machines
        .iter()
        .map(|boundary| &boundary.result)
    {
        if let terminal_psi::BoundaryMachineResult::Scalar(result) = result
            && !result.qualifications.is_empty()
        {
            for membership in domains(module, result.qualifications)? {
                if !super::super::scalar_domain(module, *membership)
                    .is_some_and(|domain| domain.carrier == result.scalar_type)
                {
                    return malformed("boundary scalar result qualification changes its carrier");
                }
            }
        }
    }
    for boundary in &module.interfaces.boundary_machines {
        if boundary.scalar_domain_requirements.is_empty() {
            continue;
        }
        for requirement in &boundary.scalar_domain_requirements {
            let carrier = boundary
                .scalar_parameters
                .get(requirement.argument_index as usize)
                .ok_or(CodecError::MalformedStructuralFoundation(
                    "boundary scalar domain requirement has no parameter",
                ))?;
            let domain = super::super::scalar_domain(module, requirement.domain).ok_or(
                CodecError::MalformedStructuralFoundation(
                    "boundary scalar requirement names an absent domain",
                ),
            )?;
            if domain.carrier != *carrier {
                return malformed("boundary scalar domain requirement changes its carrier");
            }
        }
    }
    Ok(())
}

pub(crate) fn validate_arguments(
    module: &TerminalModule,
    machine: &TerminalMachine,
    boundary: &BoundaryMachineDeclaration,
    arguments: &[ValueId],
) -> Result<(), CodecError> {
    if boundary.scalar_domain_requirements.is_empty() {
        return Ok(());
    }
    for requirement in &boundary.scalar_domain_requirements {
        let argument = arguments.get(requirement.argument_index as usize).ok_or(
            CodecError::MalformedStructuralFoundation(
                "boundary scalar domain requirement has no actual argument",
            ),
        )?;
        let actual = super::super::values(machine)
            .find(|value| value.id == *argument)
            .ok_or(CodecError::MalformedStructuralFoundation(
                "boundary scalar membership has no exact value declaration",
            ))?;
        if actual.qualifications.is_empty()
            || !domains(module, actual.qualifications)?.contains(&requirement.domain)
        {
            return malformed("boundary scalar argument lacks its required domain identity");
        }
    }
    Ok(())
}

pub(crate) fn validate_provider(
    module: &TerminalModule,
    boundary: &BoundaryMachineDeclaration,
    parameters: &[ValueDeclaration],
) -> Result<(), CodecError> {
    for (argument_index, parameter) in parameters.iter().enumerate() {
        if parameter.qualifications.is_empty() {
            continue;
        }
        let parameter_domains = domains(module, parameter.qualifications)?;
        if parameter_domains.is_empty() {
            continue;
        }
        if boundary.scalar_domain_requirements.is_empty() {
            return malformed(
                "provider candidate requires scalar membership absent from its boundary",
            );
        }
        for domain in parameter_domains {
            if !boundary.scalar_domain_requirements.iter().any(|required| {
                required.argument_index as usize == argument_index && required.domain == *domain
            }) {
                return malformed(
                    "provider candidate requires scalar membership absent from its boundary",
                );
            }
        }
    }
    Ok(())
}
