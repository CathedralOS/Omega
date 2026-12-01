/*
    Domain establishment routes: which requirement or machine may issue a domain.

    This is the sole projection point for route sources. Checked consumers
    read these identities instead of reconstructing owner authority from
    attachment names or contract placement. Public catalog references retain
    interface exposure but have their own authorization occurrence kind: they
    do not publish a private issuer for ordinary consumer selection.
*/

use crate::declaration_selection::{
    AuthoredDeclarationSelectionExposure as Exposure,
    AuthoredDeclarationSelectionKind as SelectionKind,
};
use crate::source_resolved::SymbolResolvedTrees;
use crate::source_resolved::domain::ProofFact;
use crate::source_resolved::expression::ExpressionNode;
use crate::source_resolved::name::DiagnosticName;
use crate::source_resolved::signature::{SignatureContract, SignatureContractKind};
use crate::source_resolved::types::TypeReference;
use crate::source_symbols::JoinedPath;
use crate::tables::body_expressions;
use diagnostics::Diagnostic;
use source_declarations::DomainEstablishmentRoute;
use source_text::{SourceSpan, Span};
use symbols::SymbolHandle;

use crate::selections::signature_free_requirements::{
    SignatureFreeMachineResolutionError, SignatureFreeRequirementResolutionError,
    resolve_signature_free_machine, resolve_signature_free_requirement,
};
use crate::source_resolved::data::DataMember;
use crate::source_resolved::expression::ExpressionHandle;
use language_core::ReferenceAccess;

#[derive(Debug, Clone)]
struct AuthoredRouteResolution {
    domain_symbol: SymbolHandle,
    route: DomainEstablishmentRoute,
    /*
        `(source span, selection kind, selected symbol)` records the authored
        path's segment resolutions: requirement routes retain their trait
        prefix and requirement leaf; a machine route retains its optional
        data-owner prefix plus the machine leaf.
    */
    selections: Vec<(SourceSpan, SelectionKind, SymbolHandle)>,
    exposure: Exposure,
}

/*
    Normalize authored domain-introduction relationships after every
    declaration and contract fact has a symbol.

    This is the sole projection point for the currently landed route sources.
    Checked consumers consult these identities instead of reconstructing owner
    authority from attachment names or contract placement.
*/
pub(crate) fn normalize_domain_establishment_routes(
    program: &mut SymbolResolvedTrees,
    first_domain: usize,
) -> Result<(), Diagnostic> {
    if first_domain >= program.domain_definitions.len() {
        return Ok(());
    }
    let mut resolutions = Vec::new();
    collect_authored_requirement_routes(program, first_domain, &mut resolutions)?;
    let policies = select_access_policies(program, first_domain)?;

    let mut ordinal = 0;
    program.domain_definitions.for_each_mut(|domain| {
        let current = ordinal;
        ordinal += 1;
        if current < first_domain {
            return;
        }
        if let Some(policy) = &mut domain.access_policy
            && let Some((_, implementation)) =
                policies.iter().find(|(owner, _)| *owner == domain.symbol)
        {
            policy.symbol = *implementation;
        }
        domain.establishment_routes.clear();
        for resolution in &resolutions {
            if resolution.domain_symbol == domain.symbol
                && !domain.establishment_routes.contains(&resolution.route)
            {
                domain.establishment_routes.push(resolution.route);
            }
        }
    });

    for resolution in resolutions {
        for (source_span, kind, symbol) in resolution.selections {
            record_route_selection_once(program, source_span, resolution.exposure, kind, symbol)?;
        }
    }
    Ok(())
}

/*
    `access Policy` names one named implementation (`Policy satisfies
    AccessPolicy { .. }`) by ordinary namespace selection, as a route names
    one machine: access.md, "The `access` clause selects one ordinary named
    policy implementation". Which trait that implementation satisfies is
    checked by whoever evaluates its plan; nothing here reads the plan.
*/
fn select_access_policies(
    program: &SymbolResolvedTrees,
    first_domain: usize,
) -> Result<Vec<(SymbolHandle, SymbolHandle)>, Diagnostic> {
    let mut selected = Vec::new();
    for domain in program.domain_definitions.iter().skip(first_domain) {
        let Some(policy) = &domain.access_policy else {
            continue;
        };
        let rendered = policy.path.joined_path();
        let use_span = policy
            .path
            .last()
            .expect("an access policy path is nonempty")
            .source_span();
        if domain.alias.is_some() {
            return Err(Diagnostic::error(format!(
                "domain alias `{}` cannot select an access policy; a policy belongs to its atomic declarations",
                domain.name
            ))
            .with_source_span(use_span)
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidDomainAccessPolicy));
        }
        let lookup = program
            .symbols
            .lookup_signature_free_top_level_from_source_matching(
                &rendered,
                &[symbols::SymbolKind::Conformance],
                use_span,
                |_| true,
            );
        match lookup {
            crate::source_symbols::SymbolLookup::Unique(implementation) => {
                selected.push((domain.symbol, implementation));
            }
            crate::source_symbols::SymbolLookup::NotFound => {
                return Err(Diagnostic::error(format!(
                    "domain `{}` access policy `{rendered}` names no implementation; write `{rendered} satisfies AccessPolicy {{ ... }}` or import the one meant",
                    domain.name
                ))
                .with_source_span(use_span)
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidDomainAccessPolicy));
            }
            crate::source_symbols::SymbolLookup::Ambiguous { .. } => {
                return Err(Diagnostic::error(format!(
                    "domain `{}` access policy `{rendered}` names more than one implementation",
                    domain.name
                ))
                .with_source_span(use_span)
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidDomainAccessPolicy));
            }
        }
    }
    Ok(selected)
}

fn record_route_selection_once(
    program: &mut SymbolResolvedTrees,
    source_span: SourceSpan,
    exposure: Exposure,
    kind: SelectionKind,
    symbol: SymbolHandle,
) -> Result<(), Diagnostic> {
    use crate::source_resolved::AuthoredDeclarationSelectionTarget;

    let retained = program
        .authored_declaration_selections()
        .at_source_span(source_span)
        .any(|selection| {
            selection.exposure() == exposure
                && selection.kind() == kind
                && matches!(
                    selection.target(),
                    AuthoredDeclarationSelectionTarget::Resolved(target)
                        if target.selected_symbol() == symbol
                )
        });
    if !retained {
        program
            .record_resolved_authored_declaration_selection(source_span, exposure, kind, symbol)
            .map_err(|error| {
                Diagnostic::error(format!(
                    "failed to retain domain establishment-route declaration selection: {error:?}"
                ))
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect)
            })?;
    }
    Ok(())
}

fn collect_authored_requirement_routes(
    program: &SymbolResolvedTrees,
    first_domain: usize,
    resolutions: &mut Vec<AuthoredRouteResolution>,
) -> Result<(), Diagnostic> {
    for domain in program.domain_definitions.iter().skip(first_domain) {
        if domain.alias.is_some() && !domain.authored_routes.is_empty() {
            return Err(Diagnostic::error(format!(
                "domain alias `{}` cannot author establishment routes; routes belong to its atomic declarations",
                domain.name
            ))
            .with_refusal_kind(
                diagnostics::ResolutionRefusalKind::InvalidDomainEstablishmentRoute,
            ));
        }
        for path in &domain.authored_routes {
            let rendered = path.joined_path();
            let requirement = resolve_signature_free_requirement(program, path);
            let machine = resolve_signature_free_machine(program, path);
            let resolved = match (requirement, machine) {
            (Ok(_), Ok(machine)) => {
                return Err(Diagnostic::error(format!(
                    "domain `{}` establishment route `{rendered}` is ambiguous across declaration kinds: it names both a trait requirement and machine `{}`",
                    domain.name,
                    machine.machine.name
                ))
                .with_refusal_kind(
                    diagnostics::ResolutionRefusalKind::InvalidDomainEstablishmentRoute,
                ));
            }
            (Err(_), Ok(machine)) => {
                let is_inline_conformer = program.conformances.iter().any(|conformance| {
                    conformance.rows.iter().any(|row| {
                        row.source.owns_realization()
                            && row.realization_machine == machine.machine.symbol
                    })
                });
                if !machine.machine.satisfies.is_empty() || is_inline_conformer {
                    return Err(Diagnostic::error(format!(
                        "domain `{}` establishment route `{rendered}` cannot name declared conformer `{}` as an exact-machine route; authorize its trait requirement instead",
                        domain.name, machine.machine.name
                    ))
                    .with_refusal_kind(
                        diagnostics::ResolutionRefusalKind::InvalidDomainEstablishmentRoute,
                    ));
                }
                if !machine_authorizes_domain_subject(program, machine.machine, domain.symbol)? {
                    return Err(Diagnostic::error(format!(
                        "domain `{}` authorizes `{rendered}` but that machine does not name the domain on its exact result",
                        domain.name
                    ))
                    .with_refusal_kind(
                        diagnostics::ResolutionRefusalKind::InvalidDomainEstablishmentRoute,
                    ));
                }
                let mut selections = Vec::new();
                if machine.machine.attached_data_symbol.is_valid() {
                    selections.push((
                        path_source_span(&path[..path.len() - 1]),
                        SelectionKind::DomainIssuerAuthorization,
                        machine.machine.attached_data_symbol,
                    ));
                }
                selections.push((
                    path.last().expect("route path nonempty").source_span(),
                    SelectionKind::DomainIssuerAuthorization,
                    machine.machine.symbol,
                ));
                resolutions.push(AuthoredRouteResolution {
                    domain_symbol: domain.symbol,
                    route: DomainEstablishmentRoute::ExactMachine {
                        machine: machine.machine.symbol,
                    },
                    selections,
                    exposure: if domain.is_public {
                        Exposure::PublicInterface
                    } else {
                        Exposure::PrivateImplementation
                    },
                });
                continue;
            }
            (resolved, Err(machine_error)) => resolved.map_err(|error| {
                match error {
                    SignatureFreeRequirementResolutionError::InvalidPath => Diagnostic::error(
                        format!(
                            "domain `{}` establishment route must name an exact `Trait::requirement` or one exact machine declaration",
                            domain.name
                        ),
                    ),
                    SignatureFreeRequirementResolutionError::TraitNotUnique => {
                        Diagnostic::error(format!(
                            "domain `{}` establishment route `{rendered}` does not resolve to one exact trait",
                            domain.name
                        ))
                    }
                    SignatureFreeRequirementResolutionError::RequirementNotUnique => {
                        match machine_error {
                            SignatureFreeMachineResolutionError::NotUnique => Diagnostic::error(format!(
                                "domain `{}` establishment route `{rendered}` resolves to neither one exact trait requirement nor one exact machine declaration",
                                domain.name
                            )),
                        }
                    }
                }
                .with_refusal_kind(
                    diagnostics::ResolutionRefusalKind::InvalidDomainEstablishmentRoute,
                )
            })?,
        };
            let trait_definition = resolved.declaring_trait;
            let requirement = resolved.requirement;
            if !requirement_authorizes_domain_subject(
                program,
                requirement,
                domain.symbol,
                trait_definition.is_boundary,
            )? {
                return Err(Diagnostic::error(format!(
                    "domain `{}` authorizes `{}` but that requirement does not name the domain on its exact result or an exact non-self external-root parameter",
                    domain.name,
                    path.joined_path()
                ))
                .with_refusal_kind(
                    diagnostics::ResolutionRefusalKind::InvalidDomainEstablishmentRoute,
                ));
            }
            let route = if trait_definition.is_boundary {
                DomainEstablishmentRoute::BoundaryRequirement {
                    boundary_trait: trait_definition.symbol,
                    requirement: requirement.symbol,
                }
            } else {
                DomainEstablishmentRoute::CheckedRequirement {
                    trait_definition: trait_definition.symbol,
                    requirement: requirement.symbol,
                }
            };
            let [trait_path @ .., requirement_name] = path.as_slice() else {
                unreachable!("resolved establishment route has a trait and requirement")
            };
            resolutions.push(AuthoredRouteResolution {
                domain_symbol: domain.symbol,
                route,
                selections: vec![
                    (
                        path_source_span(trait_path),
                        SelectionKind::DomainIssuerAuthorization,
                        resolved.trait_definition.symbol,
                    ),
                    (
                        requirement_name.source_span(),
                        SelectionKind::DomainIssuerAuthorization,
                        route.established_declaration(),
                    ),
                ],
                exposure: if domain.is_public {
                    Exposure::PublicInterface
                } else {
                    Exposure::PrivateImplementation
                },
            });
        }
    }
    Ok(())
}

/*
    An exact-machine route is authorized only when the named machine's own
    invocation produces the domain subject: its `ensures` memberships on
    `result` or a state return type that names the domain. Parameter subjects
    stay boundary-requirement-only; a machine route cannot borrow requirement
    authority it does not declare.
*/
fn machine_authorizes_domain_subject(
    program: &SymbolResolvedTrees,
    machine: &crate::source_resolved::machine::Machine,
    domain_symbol: SymbolHandle,
) -> Result<bool, Diagnostic> {
    if ensured_result_domain_symbols(program, program.machine_contracts(machine))
        .contains(&domain_symbol)
    {
        return Ok(true);
    }
    for state_handle in program.machine_state_handles(machine.states) {
        let state = program.machine_state(*state_handle);
        if let Some(return_type) = &state.return_type
            && type_reference_domain_symbols(program, return_type)?.contains(&domain_symbol)
        {
            return Ok(true);
        }
    }
    Ok(false)
}

fn path_source_span(path: &[DiagnosticName]) -> SourceSpan {
    let first = path
        .first()
        .expect("resolved establishment route has a trait path")
        .source_span();
    let last = path
        .last()
        .expect("resolved establishment route has a trait path")
        .source_span();
    if first.source_id == last.source_id {
        SourceSpan::new(first.source_id, Span::new(first.span.start, last.span.end))
    } else {
        first
    }
}

fn requirement_authorizes_domain_subject(
    program: &SymbolResolvedTrees,
    requirement: &crate::source_resolved::signature::StateSignature,
    domain_symbol: SymbolHandle,
    permits_external_root_parameters: bool,
) -> Result<bool, Diagnostic> {
    if ensured_result_domain_symbols(program, program.signature_contracts(requirement.contracts))
        .contains(&domain_symbol)
        || ensured_mutable_parameter_domain_symbols(program, requirement).contains(&domain_symbol)
    {
        return Ok(true);
    }
    if let Some(return_type) = &requirement.return_type
        && type_reference_domain_symbols(program, return_type)?.contains(&domain_symbol)
    {
        return Ok(true);
    }
    if permits_external_root_parameters {
        for parameter in program.state_parameters(requirement.parameters) {
            if type_reference_domain_symbols(program, &parameter.type_reference)?
                .contains(&domain_symbol)
            {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

fn type_reference_domain_symbols(
    program: &SymbolResolvedTrees,
    type_reference: &TypeReference,
) -> Result<Vec<SymbolHandle>, Diagnostic> {
    let mut domains = Vec::new();
    let mut subjects = DomainSubjectTraversal {
        bindings: Vec::new(),
        ancestors: Vec::new(),
        remaining: 4096,
    };
    collect_type_reference_domain_symbols(
        program,
        BoundDomainSubject {
            reference: type_reference,
            scope: 0,
        },
        DomainSubjectPosition::Root,
        &mut subjects,
        &mut domains,
    )?;
    Ok(domains)
}

/*
    A generic argument is interpreted in its caller's environment, not in the
    template being entered. Keeping that prefix is essential for Box<Box<T>>:
    both applications bind the same formal symbol but to different subjects.
*/
#[derive(Clone, Copy, PartialEq, Eq)]
struct BoundDomainSubject<'program> {
    reference: &'program TypeReference,
    scope: usize,
}

struct DomainSubjectTraversal<'program> {
    bindings: Vec<(SymbolHandle, BoundDomainSubject<'program>)>,
    ancestors: Vec<(SymbolHandle, usize)>,
    remaining: usize,
}

#[derive(Clone, Copy)]
enum DomainSubjectPosition {
    Root,
    OwnedMember,
}

/*
    A requirement result or external-root parameter "names" a domain when the
    qualification sits on the type itself or on an owned member position of a
    carrier it reaches: record fields, case payloads, and fixed-array elements
    all carry their declared constraints. The checked side grants those
    case-scoped positions the same way
    (`declared_owned_field_domain_identities`), so the authorization surface
    must traverse them here or `established by` can never route a sum result.
*/
fn collect_type_reference_domain_symbols<'program>(
    program: &'program SymbolResolvedTrees,
    subject: BoundDomainSubject<'program>,
    position: DomainSubjectPosition,
    traversal: &mut DomainSubjectTraversal<'program>,
    domains: &mut Vec<SymbolHandle>,
) -> Result<(), Diagnostic> {
    if traversal.remaining == 0 || traversal.ancestors.len() >= 64 {
        return Err(Diagnostic::error(
            "domain establishment subject exceeds the bounded generic member traversal; recursive expansion cannot establish a route",
        )
        .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidDomainEstablishmentRoute));
    }
    traversal.remaining -= 1;
    let child = |reference| BoundDomainSubject {
        reference,
        scope: subject.scope,
    };
    let constrained = match subject.reference {
        TypeReference::AliasUse { expansion, .. } => {
            traversal.remaining += 1;
            return collect_type_reference_domain_symbols(
                program,
                child(expansion),
                position,
                traversal,
                domains,
            );
        }
        TypeReference::Reference(reference) => {
            if matches!(position, DomainSubjectPosition::OwnedMember) {
                return Ok(());
            }
            return collect_type_reference_domain_symbols(
                program,
                child(program.child_type_reference(reference.referee)),
                position,
                traversal,
                domains,
            );
        }
        TypeReference::Constrained(constrained) => constrained,
        TypeReference::Named { symbol, .. } => {
            if let Some((_, argument)) = traversal.bindings[..subject.scope]
                .iter()
                .rev()
                .find(|(formal, _)| formal == symbol)
            {
                return collect_type_reference_domain_symbols(
                    program, *argument, position, traversal, domains,
                );
            }
            return collect_member_domain_symbols(
                program,
                *symbol,
                subject.scope,
                traversal,
                domains,
            );
        }
        TypeReference::FixedArray(array) => {
            return collect_type_reference_domain_symbols(
                program,
                child(program.child_type_reference(array.element_type)),
                position,
                traversal,
                domains,
            );
        }
        TypeReference::Generic(application) => {
            let Some(data) = program.data_definition_by_symbol(application.base_symbol) else {
                return Ok(());
            };
            let parameters = program.data_type_parameters(data.type_parameters);
            let arguments = program.child_type_references(application.arguments);
            if parameters.len() != arguments.len() {
                return Err(Diagnostic::error(
                    "domain establishment subject has a generic carrier with mismatched type arguments",
                )
                .with_refusal_kind(
                    diagnostics::ResolutionRefusalKind::InvalidDomainEstablishmentRoute,
                ));
            }
            let previous_binding_count = traversal.bindings.len();
            for (parameter, argument) in parameters.iter().zip(arguments) {
                traversal.bindings.push((parameter.symbol, child(argument)));
            }
            let result = collect_member_domain_symbols(
                program,
                application.base_symbol,
                traversal.bindings.len(),
                traversal,
                domains,
            );
            traversal.bindings.truncate(previous_binding_count);
            return result;
        }
        TypeReference::Slice(_)
        | TypeReference::ConstExpression(_)
        | TypeReference::Callable { .. }
        | TypeReference::Unit => return Ok(()),
    };
    for constraint in program
        .tables
        .types
        .constraints
        .span_or_empty(constrained.constraints)
    {
        let crate::source_resolved::types::TypeConstraint::Domain(name) = constraint else {
            continue;
        };
        let matched = program
            .domain_definitions
            .iter()
            .filter(|domain| {
                program
                    .symbols
                    .source_reference_can_see_symbol(name.name.source_span(), domain.symbol)
                    && crate::names::domain_name_reaches(
                        &program.symbols,
                        domain.symbol,
                        domain.name.as_str(),
                        name.name.as_str(),
                        name.name.source_span(),
                    )
            })
            .map(|domain| domain.symbol)
            .collect::<Vec<_>>();
        for matching in matched {
            for atom in atomic_domain_symbols(program, matching) {
                if !domains.contains(&atom) {
                    domains.push(atom);
                }
            }
        }
    }
    collect_type_reference_domain_symbols(
        program,
        child(program.child_type_reference(constrained.base_type)),
        position,
        traversal,
        domains,
    )
}

/*
    Domains declared on the owned member positions of a named carrier: record
    fields and case payload fields alike. A payload's qualification is
    conditional on its exact case, but for route authorization the question is
    only whether the domain is named on an actual subject. Generic arguments
    are substituted only when a declared member reaches their formal; scanning
    the argument list itself would authorize phantom, unrepresented subjects.
    This discovers a route, not a grant: checking still establishes each exact
    carrier, selected case, target domain and invocation independently.
*/
fn collect_member_domain_symbols<'program>(
    program: &'program SymbolResolvedTrees,
    data_symbol: SymbolHandle,
    scope: usize,
    traversal: &mut DomainSubjectTraversal<'program>,
    domains: &mut Vec<SymbolHandle>,
) -> Result<(), Diagnostic> {
    if traversal.ancestors.contains(&(data_symbol, scope)) {
        return Ok(());
    }
    let Some(data) = program.data_definition_by_symbol(data_symbol) else {
        return Ok(());
    };
    traversal.ancestors.push((data_symbol, scope));
    for member in program.data_members(data.storage.members) {
        let fields = match member {
            DataMember::Field(field) => std::slice::from_ref(field),
            DataMember::Variant(variant) => program.data_payload_fields(variant.payload),
        };
        for field in fields {
            collect_type_reference_domain_symbols(
                program,
                BoundDomainSubject {
                    reference: &field.type_reference,
                    scope,
                },
                DomainSubjectPosition::OwnedMember,
                traversal,
                domains,
            )?;
        }
    }
    traversal.ancestors.pop();
    Ok(())
}

fn ensured_result_domain_symbols(
    program: &SymbolResolvedTrees,
    contracts: &[SignatureContract],
) -> Vec<SymbolHandle> {
    let mut domains = Vec::new();
    for contract in contracts
        .iter()
        .filter(|contract| contract.kind == SignatureContractKind::Ensures)
    {
        for fact in program.proof_facts(contract.facts) {
            let ProofFact::Membership(membership) = fact else {
                continue;
            };
            if !expression_is_bare_result(program, membership.value) {
                continue;
            }
            for domain_symbol in atomic_domain_symbols(program, membership.domain_symbol) {
                if domain_symbol.is_valid() && !domains.contains(&domain_symbol) {
                    domains.push(domain_symbol);
                }
            }
        }
    }
    domains
}

/*
    The out-parameter establishment surface: an `ensures` membership that
    names an exact mutable non-self parameter mints the domain into caller
    storage the provider writes, the same authority `ensures result in D`
    carries on the result. Other parameters are inputs — a provider cannot
    establish into them — so they stay caller premises here.
*/
fn ensured_mutable_parameter_domain_symbols(
    program: &SymbolResolvedTrees,
    requirement: &crate::source_resolved::signature::StateSignature,
) -> Vec<SymbolHandle> {
    let mut domains = Vec::new();
    for contract in program
        .signature_contracts(requirement.contracts)
        .iter()
        .filter(|contract| contract.kind == SignatureContractKind::Ensures)
    {
        for fact in program.proof_facts(contract.facts) {
            let ProofFact::Membership(membership) = fact else {
                continue;
            };
            let ExpressionNode::Name(path) = body_expressions(program).expression(membership.value)
            else {
                continue;
            };
            let [name] = body_expressions(program).name_path_members(path.members) else {
                continue;
            };
            let names_out_parameter =
                program
                    .state_parameters(requirement.parameters)
                    .iter()
                    .any(|parameter| {
                        mutable_reference_parameter(program, &parameter.type_reference)
                            && (parameter.name.as_str() == name.as_str()
                                || parameter.symbol == path.symbol
                                || parameter.symbol == path.head_symbol)
                    });
            if !names_out_parameter {
                continue;
            }
            for domain_symbol in atomic_domain_symbols(program, membership.domain_symbol) {
                if domain_symbol.is_valid() && !domains.contains(&domain_symbol) {
                    domains.push(domain_symbol);
                }
            }
        }
    }
    domains
}

/*
    Caller-visible mutability: the parameter must borrow caller storage it
    can write (`@mutable T`, possibly under constraints). An owned `mutable` binding
    dies with the callee — nothing it mints reaches the caller.
*/
fn mutable_reference_parameter(
    program: &SymbolResolvedTrees,
    type_reference: &TypeReference,
) -> bool {
    match type_reference {
        TypeReference::Reference(reference) => reference.storage.access == ReferenceAccess::Mutable,
        TypeReference::Constrained(constrained) => mutable_reference_parameter(
            program,
            program.child_type_reference(constrained.storage.base_type),
        ),
        _ => false,
    }
}

fn atomic_domain_symbols(
    program: &SymbolResolvedTrees,
    domain_symbol: SymbolHandle,
) -> Vec<SymbolHandle> {
    fn expand(
        program: &SymbolResolvedTrees,
        domain_symbol: SymbolHandle,
        stack: &mut Vec<SymbolHandle>,
        output: &mut Vec<SymbolHandle>,
    ) {
        if !domain_symbol.is_valid() || stack.contains(&domain_symbol) {
            return;
        }
        let Some(domain) = domain_definition(program, domain_symbol) else {
            return;
        };
        let Some(alias) = domain.alias.as_ref() else {
            if !output.contains(&domain_symbol) {
                output.push(domain_symbol);
            }
            return;
        };
        stack.push(domain_symbol);
        for constituent in &alias.constituents {
            expand(program, constituent.domain_symbol, stack, output);
        }
        stack.pop();
    }

    let mut output = Vec::new();
    expand(program, domain_symbol, &mut Vec::new(), &mut output);
    output
}

fn domain_definition(
    program: &SymbolResolvedTrees,
    symbol: SymbolHandle,
) -> Option<&crate::source_resolved::domain::DomainDefinition> {
    program.domain_definition_by_symbol(symbol)
}

fn expression_is_bare_result(program: &SymbolResolvedTrees, expression: ExpressionHandle) -> bool {
    let ExpressionNode::Name(path) = program.tables.bodies.expressions.expression(expression)
    else {
        return false;
    };
    let [name] = body_expressions(program).name_path_members(path.members) else {
        return false;
    };
    language_core::is_reserved_result(name.as_str())
}
