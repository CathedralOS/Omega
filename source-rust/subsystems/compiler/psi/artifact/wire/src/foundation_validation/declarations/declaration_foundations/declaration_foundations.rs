// Declaration-level foundation checks for structural domains, services and installation-bound
// reach ceilings, `BoundaryMachineDeclaration` headers, and `ProviderCandidateConformance`
// records. Submodules `calling_signatures` and `opaque_representations` own calling ABI
// census/telescope checks and opaque carrier validation.

// This module verifies declaration and boundary-provider consistency across decoded module
// tables; per-operation call-site validation lives in `foundation_validation::calls`.

use super::super::{
    has_structural_type, require_known_services, validate_service_parent_graph,
    validate_structural_parameters, validate_structural_qualifications,
};

use super::super::super::wire::strictly_increasing;
use crate::codec_error::{CodecError, malformed};
use semantic_vocabulary::{Proposition, PropositionContext, ScalarTerm, StructuralPlaceKind};
use terminal_psi::TerminalModule;
use terminal_psi::{BoundaryMachineDeclaration, ProviderCandidateConformance, TerminalMachine};
use terminal_semantics::{
    StructuralDeclarations, domain_predicate_is_closed, qualification_path_carrier,
};

pub(crate) mod calling_signatures;
pub(crate) mod opaque_representations;
pub(crate) use calling_signatures::validate as validate_calling_signatures;

pub(crate) fn validate_domains(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
) -> Result<(), CodecError> {
    let module = analyses.module();
    let types = analyses.types();
    for domain in &module.types.structural_domains {
        if !domain.required_memberships_are_well_formed(&module.types.structural_domains) {
            return malformed(
                "structural domain has ambiguous, cyclic or wrong-carrier prerequisites",
            );
        }
        if domain.complete_predicate_theory
            && !domain
                .required_domain_closure(&module.types.structural_domains)
                .is_some_and(|nodes| {
                    nodes
                        .into_iter()
                        .all(|node| node.complete_predicate_theory && node.predicate.is_some())
                })
        {
            return malformed("complete structural domain lost part of its required theory");
        }
        if !strictly_increasing(
            domain
                .establishment_routes
                .as_deref()
                .unwrap_or_default()
                .iter(),
        ) {
            return malformed("structural domain issuer routes must be canonical and unique");
        }
        for route in domain.establishment_routes.as_deref().unwrap_or_default() {
            let declaration = route.declaration().identity();
            let callable = route.identity();
            if !module
                .identities
                .text(declaration)
                .is_some_and(|text| !text.is_empty())
                || !module
                    .identities
                    .text(callable)
                    .is_some_and(|text| !text.is_empty())
            {
                return malformed(
                    "structural domain issuer declaration and callable identities must be present",
                );
            }
        }
        if domain
            .predicate
            .as_ref()
            .is_some_and(|predicate| !domain_predicate_is_closed(types, domain.carrier, predicate))
        {
            return malformed(
                "structural domain predicate escapes its declared subject or carrier",
            );
        }
        if types.find_declaration(domain.carrier).is_none() {
            return malformed("structural domain references an unknown carrier type");
        }
    }
    Ok(())
}

pub(crate) fn validate_services(module: &TerminalModule) -> Result<(), CodecError> {
    validate_service_parent_graph(module)?;
    require_known_services(module, &module.interfaces.root_service_reach.concrete)?;
    for dependency in &module
        .interfaces
        .root_service_reach
        .installation_dependencies
    {
        if dependency.requirement_identity.is_absent() {
            return malformed("installation reach requirement identity must be nonempty");
        }
        require_known_services(module, &dependency.upper_bound)?;
        let mut boundaries = module
            .interfaces
            .boundary_machines
            .iter()
            .filter(|boundary| boundary.identity == dependency.requirement_identity);
        let Some(boundary) = boundaries.next().filter(|_| boundaries.next().is_none()) else {
            return malformed("installation reach dependency has no exact boundary declaration");
        };
        if !boundary.service_reach_is_installation_bound {
            return malformed("installation reach dependency names a fixed requirement");
        }
        let matches_ceiling = if boundary.fixed_service_reach.is_empty()
            && strictly_increasing(dependency.upper_bound.iter())
        {
            dependency.upper_bound == boundary.published_service_ceiling
        } else {
            let mut reach = boundary.fixed_service_reach.clone();
            reach.extend(dependency.upper_bound.iter().copied());
            reach.sort_unstable();
            reach.dedup();
            reach == boundary.published_service_ceiling
        };
        if !matches_ceiling {
            return malformed(
                "installation reach dependency differs from its exact published bound",
            );
        }
    }
    Ok(())
}

pub(crate) fn validate_boundary_machine(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    boundary: &BoundaryMachineDeclaration,
) -> Result<(), CodecError> {
    let module = analyses.module();
    terminal_psi::validate_numeric_intrinsic_signature(boundary, &module.types.structural_types)
        .map_err(CodecError::MalformedStructuralFoundation)?;
    terminal_semantics::closed_conformances::validate_boundary_callable(module, boundary)
        .map_err(CodecError::MalformedStructuralFoundation)?;
    if !module
        .identities
        .text(boundary.owner.identity())
        .is_some_and(|text| !text.is_empty())
    {
        return malformed("boundary schema owner identity must be present");
    }
    if boundary.kind != terminal_psi::BoundaryRequirementKind::Machine
        && boundary.attachment.is_some()
    {
        return malformed("boundary requirement kind has an invalid nominal attachment");
    }
    if boundary
        .attachment
        .is_some_and(|attachment| analyses.types().find_declaration(attachment).is_none())
    {
        return malformed("boundary machine has an unknown attachment type");
    }
    validate_structural_parameters(analyses, &boundary.structural_parameters)?;
    terminal_semantics::closed_conformances::validate_boundary_result_lifetimes(module, boundary)
        .map_err(CodecError::MalformedStructuralFoundation)?;
    terminal_semantics::references::validate_declared_boundary_reference_outputs(
        &module.types.structural_types,
        boundary,
    )
    .map_err(CodecError::MalformedStructuralFoundation)?;
    super::super::scalar_observations::boundary(analyses, boundary)?;
    if let terminal_psi::BoundaryMachineResult::Structural(result) = &boundary.result {
        if analyses
            .types()
            .find_declaration(result.structural_type)
            .is_none()
        {
            return malformed("boundary result references an unknown structural type");
        }
        validate_structural_qualifications(
            analyses,
            result.structural_type,
            &result.qualifications,
            &result.projected_qualifications,
        )?;
    }
    if !boundary.has_valid_parameter_order() {
        return malformed("boundary parameter order does not cover its lanes exactly");
    }
    for requirement in &boundary.requires {
        let Some(parameter) = boundary
            .structural_parameters
            .get(requirement.argument_index as usize)
        else {
            return malformed("boundary requirement has an unknown argument index");
        };
        let Some(domain) = module.structural_domain(requirement.domain) else {
            return malformed("boundary requirement references an unknown domain");
        };
        if qualification_path_carrier(
            analyses.types(),
            parameter.structural_type,
            &requirement.path,
        ) != Some(domain.carrier)
        {
            return malformed("boundary requirement domain has the wrong path carrier");
        }
    }
    for guarantee in &boundary.normal_qualifications {
        let Some(parameter) = boundary
            .structural_parameters
            .get(guarantee.argument_index as usize)
        else {
            return malformed("boundary normal guarantee has unknown parameter");
        };
        let Some(domain) = module.structural_domain(guarantee.domain) else {
            return malformed("boundary normal guarantee has unknown domain");
        };
        if parameter.access != terminal_psi::StructuralAccess::MutableBorrow
            || qualification_path_carrier(
                analyses.types(),
                parameter.structural_type,
                &guarantee.path,
            ) != Some(domain.carrier)
        {
            return malformed("boundary normal guarantee has the wrong mutable path carrier");
        }
    }
    require_known_services(module, &boundary.published_service_ceiling)?;
    require_known_services(module, &boundary.fixed_service_reach)?;
    if boundary.service_reach_is_installation_bound
        && (boundary.kind != terminal_psi::BoundaryRequirementKind::Trait
            || !boundary.fixed_service_reach.is_empty())
    {
        return malformed("installation-bound reach must be an abstract trait requirement");
    }
    require_known_services(module, &boundary.published_synchronous_entries)?;
    validate_boundary_scalar_rows(boundary)?;
    if let Some(checked) = &boundary.declaration
        && let Some(deps) = checked.operational_dependencies.as_deref()
    {
        let crashes = terminal_semantics::static_reach::crash_flags(&boundary.crash_routes);
        let published = [
            checked.source.published_may_suspend,
            checked.source.published_may_block,
            crashes[0],
            crashes[1],
            !boundary.unconditional_termination,
        ];
        for (axis, dep) in deps.iter().enumerate() {
            if dep.concrete && !dep.parameters.is_empty() {
                return malformed(
                    "boundary operational dependency cannot combine concrete true with delegated binders",
                );
            }
            if dep.parameters.windows(2).any(|pair| pair[0] >= pair[1]) {
                return malformed(
                    "boundary operational dependency binder indices are not strictly ordered",
                );
            }
            for &arg_index in &dep.parameters {
                if !matches!(
                    checked.method_arguments.get(arg_index as usize),
                    Some(terminal_psi::ClosedReachArgument::Machine { .. })
                ) {
                    return malformed(
                        "boundary operational dependency references a non-machine method argument",
                    );
                }
            }
            if dep.concrete && !published[axis] {
                return malformed(
                    "boundary operational dependency concrete effect is missing from published boundary contract",
                );
            }
            if !dep.concrete && dep.parameters.is_empty() && published[axis] {
                return malformed(
                    "boundary publishes an operational effect without fixed or delegated source",
                );
            }
        }
    }
    if let Some(owner) = boundary.owning_service {
        if boundary.kind != terminal_psi::BoundaryRequirementKind::Trait {
            return malformed("non-trait boundary names an owning service");
        }
        require_known_services(module, &[owner])?;
    }
    Ok(())
}

pub(crate) fn validate_provider_candidate(
    module: &TerminalModule,
    candidate: &ProviderCandidateConformance,
) -> Result<(), CodecError> {
    if candidate.receiving_application.is_absent() {
        if !candidate.declaration_application.is_absent()
            || !candidate.receiving_region_arguments.is_empty()
        {
            return malformed("provider regions have no receiving application");
        }
    } else if !module
        .identities
        .text(candidate.declaration_application)
        .is_some_and(|text| !text.is_empty())
        || !module
            .identities
            .text(candidate.receiving_application)
            .is_some_and(|text| !text.is_empty())
        || candidate.receiving_region_arguments.iter().any(|region| {
            !module
                .identities
                .text(*region)
                .is_some_and(|text| !text.is_empty())
        })
    {
        return malformed("provider receiving application references an empty identity");
    }
    if candidate.requirement_identity.is_absent()
        || !module
            .identities
            .text(candidate.source_requirement_identity)
            .is_some_and(|text| !text.is_empty())
        || !module
            .identities
            .text(candidate.source_candidate_identity)
            .is_some_and(|text| !text.is_empty())
        || candidate.provider_identity.is_absent()
        || candidate.candidate_identity.is_absent()
        || !module
            .identities
            .text(candidate.provider_declaration.identity())
            .is_some_and(|text| !text.is_empty())
    {
        return malformed("provider candidate identities must be nonempty");
    }
    let Some(boundary) = module.boundary_machine(candidate.boundary) else {
        return malformed("provider candidate references an unknown terminal ID");
    };
    if !candidate.receiving_application.is_absent()
        && boundary.kind != terminal_psi::BoundaryRequirementKind::Trait
    {
        return malformed("provider receiving trait application names a non-trait boundary");
    }
    let Some(machine) = module.machine(candidate.candidate) else {
        return malformed("provider candidate references an unknown terminal ID");
    };
    if boundary.role != terminal_psi::BoundaryDeclarationRole::Callable {
        return malformed("provider candidate references contract evidence rather than a callable");
    }
    validate_provider_scalar_contract(boundary, machine, &module.types.structural_domains)?;
    super::super::scalar_boundary_contracts::validate_provider(
        module,
        boundary,
        &machine.parameters,
    )?;
    for parameter in &candidate.signature.parameters {
        if !has_structural_type(module, parameter.structural_type) {
            return malformed("provider signature references an unknown structural type");
        }
        if parameter
            .qualifications
            .iter()
            .any(|domain| module.structural_domain(*domain).is_none())
        {
            return malformed("provider signature references an unknown structural domain");
        }
    }
    require_known_services(module, &candidate.refinement.realized_service_ceiling)?;
    Ok(())
}

fn validate_boundary_scalar_rows(boundary: &BoundaryMachineDeclaration) -> Result<(), CodecError> {
    let Some(formals) = boundary.scalar_contract_parameters() else {
        return malformed("boundary scalar contract formals overflow");
    };
    let parameter_places = || {
        boundary.structural_parameters.iter().map(|parameter| {
            (
                parameter.place,
                StructuralPlaceKind::Parameter {
                    position: parameter.position,
                },
            )
        })
    };
    let requires = PropositionContext::from_value_types_and_places(
        formals.iter().map(|formal| (formal.id, formal.scalar_type)),
        parameter_places(),
    )
    .map_err(|_| CodecError::MalformedStructuralFoundation("boundary scalar requires telescope"))?;
    for proposition in &boundary.scalar_requires {
        requires.validate(proposition).map_err(|_| {
            CodecError::MalformedStructuralFoundation(
                "boundary scalar requires names an undeclared formal",
            )
        })?;
    }
    if boundary.scalar_ensures.is_empty() {
        return Ok(());
    }
    let result_formal = boundary
        .scalar_contract_result()
        .map(|formal| (formal.id, formal.scalar_type));
    let result_place = boundary
        .structural_contract_result()
        .map(|(place, _)| (place, StructuralPlaceKind::Result));
    let ensures = PropositionContext::from_value_types_and_places(
        formals
            .iter()
            .map(|formal| (formal.id, formal.scalar_type))
            .chain(result_formal),
        parameter_places().chain(result_place),
    )
    .map_err(|_| CodecError::MalformedStructuralFoundation("boundary scalar ensures telescope"))?;
    for proposition in &boundary.scalar_ensures {
        ensures.validate(proposition).map_err(|_| {
            CodecError::MalformedStructuralFoundation(
                "boundary scalar ensures names an undeclared formal",
            )
        })?;
    }
    Ok(())
}

fn validate_provider_scalar_contract(
    boundary: &BoundaryMachineDeclaration,
    machine: &TerminalMachine,
    domains: &[terminal_psi::StructuralDomainDeclaration],
) -> Result<(), CodecError> {
    if boundary.scalar_parameters.len() != machine.parameters.len()
        || boundary
            .scalar_parameters
            .iter()
            .zip(&machine.parameters)
            .any(|(required, actual)| *required != actual.scalar_type)
    {
        return malformed("provider candidate scalar signature disagrees with its boundary");
    }
    if !boundary.result.accepts_provider_result(
        &machine.result,
        boundary.identity,
        boundary
            .declaration
            .as_ref()
            .map(|callable| &callable.source.state),
        domains,
    ) {
        return malformed("provider candidate result disagrees with its boundary");
    }
    if boundary.structural_parameters.len() != machine.structural_parameters.len()
        || boundary
            .structural_parameters
            .iter()
            .zip(&machine.structural_parameters)
            .any(|(required, actual)| {
                required.position != actual.position
                    || required.structural_type != actual.structural_type
            })
    {
        return malformed("provider candidate structural signature disagrees with its boundary");
    }
    if !machine.contract.erased_scalar_formals.is_empty()
        || !machine.contract.erased_proof_formals.is_empty()
    {
        return malformed("provider candidate carries erased formals its boundary cannot bind");
    }
    let Some(formals) = boundary.scalar_contract_parameters() else {
        return malformed("boundary scalar contract formals overflow");
    };
    if boundary.scalar_requires.is_empty() && boundary.scalar_ensures.is_empty() {
        if machine
            .contract
            .source_checked_requires
            .iter()
            .flat_map(non_truth_conjuncts)
            .next()
            .is_some()
        {
            return malformed(
                "provider candidate requires beyond its boundary's declared obligations",
            );
        }
        return Ok(());
    }
    let mut substitutions: Vec<_> = formals
        .iter()
        .zip(&machine.parameters)
        .map(|(formal, actual)| (formal.id, ScalarTerm::value(actual.id, actual.scalar_type)))
        .collect();
    if let Some(formal) = boundary.scalar_contract_result()
        && let Some(actual) = machine.result.scalar()
    {
        let replacement = ScalarTerm::value(actual.id, actual.scalar_type);
        if let Some((_, existing)) = substitutions.iter_mut().find(|(id, _)| *id == formal.id) {
            *existing = replacement;
        } else {
            substitutions.push((formal.id, replacement));
        }
    }
    let mut places: Vec<_> = boundary
        .structural_parameters
        .iter()
        .zip(&machine.structural_parameters)
        .map(|(formal, actual)| (formal.place, (actual.place, Vec::new())))
        .collect();
    if let Some((formal, _)) = boundary.structural_contract_result()
        && let Some(actual) = machine.result.structural()
    {
        let replacement = (actual.place, Vec::new());
        if let Some((_, existing)) = places.iter_mut().find(|(id, _)| *id == formal) {
            *existing = replacement;
        } else {
            places.push((formal, replacement));
        }
    }
    let instantiate = |row: &Proposition| {
        let values = terminal_semantics::substitution::substitute_proposition_values(
            row,
            substitutions.as_slice(),
        )?;
        terminal_semantics::substitution::substitute_proposition_structural_places(
            &values,
            places.as_slice(),
        )
    };
    if boundary.scalar_requires.is_empty() {
        if machine
            .contract
            .source_checked_requires
            .iter()
            .flat_map(non_truth_conjuncts)
            .next()
            .is_some()
        {
            return malformed(
                "provider candidate requires beyond its boundary's declared obligations",
            );
        }
    } else {
        let declared = boundary
            .scalar_requires
            .iter()
            .map(instantiate)
            .collect::<Result<Vec<_>, _>>()
            .map_err(CodecError::MalformedStructuralFoundation)?;
        let declared_conjuncts = declared
            .iter()
            .flat_map(non_truth_conjuncts)
            .collect::<Vec<_>>();
        if machine
            .contract
            .source_checked_requires
            .iter()
            .flat_map(non_truth_conjuncts)
            .any(|part| !declared_conjuncts.contains(&part))
        {
            return malformed(
                "provider candidate requires beyond its boundary's declared obligations",
            );
        }
    }
    if boundary.scalar_ensures.is_empty() {
        return Ok(());
    }
    let roster = machine
        .contract
        .ensures
        .iter()
        .flat_map(|clause| non_truth_conjuncts(&clause.proposition))
        .collect::<Vec<_>>();
    for row in &boundary.scalar_ensures {
        let substituted = instantiate(row).map_err(CodecError::MalformedStructuralFoundation)?;
        if !non_truth_conjuncts(&substituted).all(|part| roster.contains(&part)) {
            return malformed(
                "provider candidate does not ensure its boundary's declared guarantees",
            );
        }
    }
    Ok(())
}

fn non_truth_conjuncts(proposition: &Proposition) -> impl Iterator<Item = &Proposition> {
    let slice = if let Proposition::Conjunction(parts) = proposition {
        parts.as_slice()
    } else if matches!(proposition, Proposition::Truth) {
        &[]
    } else {
        std::slice::from_ref(proposition)
    };
    slice
        .iter()
        .filter(|part| !matches!(part, Proposition::Truth))
}
