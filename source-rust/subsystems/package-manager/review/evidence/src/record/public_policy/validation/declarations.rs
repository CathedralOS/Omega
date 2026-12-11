// Structural validation for public traits, operators, conformances, domains, propositions, and evidence interfaces.

use super::{Result, Scope};
use crate::record::PackagePolicyConformanceShape;
use crate::record::PackagePolicyDomainShape;
use crate::record::PackagePolicyOperatorShape;
use crate::record::PackagePolicyPublicApi;
use crate::record::PackagePolicyTraitShape;
use crate::record::PackageReviewDomainAccessCallerRule;
use crate::record::PackageReviewDomainAccessPlan;
use crate::record::PackageReviewDomainAccessRegion;
use crate::record::PackageReviewDomainEstablishmentRoute;
use crate::record::PackageReviewDomainRequirements;
use crate::record::PackageReviewEvidenceInterface;
use crate::record::PackageReviewPropositionBinderKind;
use crate::record::PackageReviewPropositionShape;
use crate::record::PackageReviewPublicPropositionBody;
use crate::record::PackageReviewTypeIdentity;
use crate::record::package::callable_policy::validation::signature::lifetimes;
use crate::record::package::callable_policy::validation::signature::owned_pair;
use crate::record::package::callable_policy::validation::signature::value_type;
use crate::record::validation::behavior;
use crate::record::validation::contracts;
use crate::record::validation::ordered;
use crate::record::validation::signatures;
use crate::record::{PackageReviewNominalIdentity, PackageReviewNominalOwner};

pub(super) fn trait_shape(value: &PackagePolicyTraitShape, api: &PackagePolicyPublicApi) -> Result {
    let scope = super::scope(&value.type_parameters, value.lifetime_parameter_count);
    signatures::parameters(&scope, 0)?;
    signatures::evidence_parameters(&value.type_parameters, &value.conformance_bounds, &scope)?;
    for parent in &value.parents {
        application(
            &parent.identity,
            &parent.lifetime_arguments,
            &parent.arguments,
            &scope,
            api,
            &value.identity.owner,
        )?;
    }
    let mut projected_result_paths: Vec<&[terminal_psi::LifetimeMember]> = Vec::new();
    let mut requirements_strictly_ascending = true;
    for (requirement_index, requirement) in value.requirements.iter().enumerate() {
        owned_pair(&value.identity, &requirement.identity)?;
        if requirement_index > 0 {
            let previous_identity = &value.requirements[requirement_index - 1].identity;
            if requirements_strictly_ascending && previous_identity < &requirement.identity {
                // Strictly ascending identities guarantee uniqueness in O(1).
            } else if previous_identity == &requirement.identity {
                return Err("public trait repeats an exact requirement");
            } else {
                requirements_strictly_ascending = false;
                if value.requirements[..requirement_index]
                    .iter()
                    .any(|prior| prior.identity == requirement.identity)
                {
                    return Err("public trait repeats an exact requirement");
                }
            }
        }
        if requirement.admitted_same_stack_bytes != 0
            && (!value.is_boundary || requirement.has_default_realization)
        {
            return Err("only a bodyless boundary requirement can declare foreign stack demand");
        }
        let mut scope = signatures::child(
            &scope,
            &requirement.type_parameters,
            requirement.lifetime_parameter_count,
        )?;
        signatures::evidence_parameters(
            &requirement.type_parameters,
            &requirement.conformance_bounds,
            &scope,
        )?;
        signatures::formals(&mut scope, &requirement.parameters, |value| {
            (&value.name, &value.type_identity)
        })?;
        signatures::result(&mut scope, requirement.return_type.as_ref())?;
        signatures::parameters(&scope, 0)?;
        contracts::roster(&requirement.contracts, &scope, 0)?;
        behavior::validate(
            requirement.published_crash.as_deref().unwrap_or_default(),
            requirement.service_reach.as_deref().unwrap_or_default(),
            &requirement.synchronous_invocations,
            &requirement.termination,
            &scope,
            0,
        )?;
        if requirement.service_reach_is_installation_bound && requirement.service_reach.is_none() {
            return Err("installation-bound public requirement has no declared service limit");
        }
        let positions = requirement
            .structural_parameter_positions()
            .unwrap_or_default();
        ordered(positions)?;
        if positions
            .last()
            .is_some_and(|&position| position as usize >= requirement.parameters.len())
        {
            return Err("structural parameter names an unknown source parameter");
        }
        ordered(&requirement.returned_borrow_origins)?;
        let mut has_root_borrow = false;
        let mut has_empty_projected_result = false;
        let mut projected_origin_count = 0usize;
        projected_result_paths.clear();
        for origin in &requirement.returned_borrow_origins {
            if origin.parameter_index().is_some() {
                // A root result can name several entire parameters.
                has_root_borrow = true;
            }
            if let crate::record::PackageReviewBorrowOrigin::Projected(lifetime) = &origin.origin {
                use terminal_psi::{
                    BoundaryLifetimeDependency as Input, LifetimeMember, StructuralAccess,
                };
                projected_origin_count += 1;
                ordered(&lifetime.inputs)?;
                ordered(&lifetime.results)?;
                if requirement.return_type.is_none()
                    || lifetime.inputs.is_empty()
                    || lifetime.results.is_empty()
                    || !crate::record::PackageReviewReturnedBorrowOrigin::has_projected_paths(
                        lifetime,
                    )
                {
                    return Err(
                        "projected returned borrow requires an input, a result and a member path",
                    );
                }
                let valid_path = |path: &[LifetimeMember]| {
                    path.iter().all(|member| match member {
                        LifetimeMember::Field(name) | LifetimeMember::Case(name) => {
                            !name.is_empty()
                        }
                        _ => true,
                    })
                };
                for path in &lifetime.results {
                    if path.is_empty() {
                        has_empty_projected_result = true;
                    }
                    if !valid_path(path) || (has_root_borrow && path.is_empty()) {
                        return Err(
                            "projected returned borrow has an invalid or repeated result path",
                        );
                    }
                    projected_result_paths.push(path);
                }
                for input in &lifetime.inputs {
                    let (index, access) = match input {
                        Input::Referent {
                            argument_index,
                            access,
                        } => (argument_index, access),
                        Input::Stored {
                            argument_index,
                            access,
                            path,
                        } => {
                            if !valid_path(path) {
                                return Err("projected returned borrow has an invalid input path");
                            }
                            (argument_index, access)
                        }
                    };
                    if *index as usize >= positions.len() || *access == StructuralAccess::Owned {
                        return Err("projected returned borrow has an invalid structural input");
                    }
                }
            }
            if origin
                .parameter_index()
                .is_some_and(|index| index as usize >= positions.len())
            {
                return Err("returned borrow names an unknown structural parameter");
            }
            if let Some(carrier) = origin.invocation_carrier() {
                value_type(carrier)?;
            }
        }
        if !projected_result_paths.is_empty() {
            if has_root_borrow && has_empty_projected_result {
                return Err("projected returned borrow has an invalid or repeated result path");
            }
            if projected_origin_count > 1 && projected_result_paths.len() > 1 {
                projected_result_paths.sort_unstable();
                if projected_result_paths
                    .windows(2)
                    .any(|pair| pair[0] == pair[1])
                {
                    return Err("projected returned borrow has an invalid or repeated result path");
                }
            }
        }
        ordered(&requirement.parameter_qualification_preconditions)?;
        for qualification in &requirement.parameter_qualification_preconditions {
            if qualification.structural_index() as usize >= positions.len() {
                return Err("qualification names an unknown structural parameter");
            }
            qualification.domain().validate_resolved()?;
        }
    }
    Ok(())
}

pub(super) fn operator(value: &PackagePolicyOperatorShape) -> Result {
    let mut scope = super::scope(&value.type_parameters, value.lifetime_parameter_count);
    signatures::formals(&mut scope, &value.parameters, |value| {
        (&value.name, &value.type_identity)
    })?;
    signatures::result(&mut scope, value.return_type.as_ref())?;
    signatures::parameters(&scope, 0)?;
    contracts::roster(&value.contracts, &scope, 0)?;
    behavior::crash(&value.published_crash, &scope, 0)
}

pub(super) fn conformance(
    value: &PackagePolicyConformanceShape,
    api: &PackagePolicyPublicApi,
) -> Result {
    let scope = validate_conformance_scope(value)?;
    evidence(&value.interface, &scope, api, &value.identity.owner)
}

pub(super) fn conformance_scope(value: &PackagePolicyConformanceShape) -> Result {
    validate_conformance_scope(value).map(|_| ())
}

fn validate_conformance_scope(
    value: &PackagePolicyConformanceShape,
) -> std::result::Result<Scope<'_>, &'static str> {
    value.identity.validate_resolved()?;
    let scope = super::scope(&value.type_parameters, value.lifetime_parameter_count);
    signatures::parameters(&scope, 0)?;
    contracts::evidence(&value.interface, &scope)?;
    Ok(scope)
}

pub(super) fn domain(value: &PackagePolicyDomainShape) -> Result {
    let scope = Scope {
        domain_subject: true,
        ..super::scope(&value.type_parameters, 0)
    };
    signatures::parameters(&scope, 0)?;
    value_type(&value.target_type)?;
    for value in &value.index_arguments {
        value_type(value)?;
    }
    ordered(&value.predicate_facts)?;
    for fact in &value.predicate_facts {
        contracts::fact(fact, &scope, 0)?;
    }
    if value.predicate_presence == language_core::DomainPredicatePresence::Absent
        && !value.predicate_facts.is_empty()
    {
        return Err("bodyless public domain retains predicate facts");
    }
    match &value.requirements {
        PackageReviewDomainRequirements::Legacy(legacy) => {
            if let Some(atoms) = legacy {
                ordered(atoms)?;
                for atom in atoms {
                    atom.validate_resolved()?;
                }
            }
        }
        PackageReviewDomainRequirements::Inherited(atoms)
        | PackageReviewDomainRequirements::Alias(atoms) => {
            if matches!(
                value.requirements,
                PackageReviewDomainRequirements::Alias(_)
            ) && (atoms.is_empty()
                || value.issuance.is_some()
                || value.access_plan.is_some()
                || value.classification.is_some()
                || !value.semantic_roles.is_empty()
                || value.predicate_presence.is_present()
                || !value.predicate_facts.is_empty())
            {
                return Err(
                    "a transparent domain alias needs constituents and cannot declare predicates, roles, issuance or access rules",
                );
            }
            super::ordered_by(atoms, |left, right| {
                (&left.declaration, &left.arguments).cmp(&(&right.declaration, &right.arguments))
            })?;
            for atom in atoms {
                atom.declaration.validate_resolved()?;
                for argument in &atom.arguments {
                    value_type(argument)?;
                }
                domain_issuance(atom.issuance.as_deref())?;
                if let Some(access_plan) = &atom.access_plan {
                    domain_access_plan(access_plan)?;
                }
            }
        }
    }
    ordered(&value.semantic_roles)?;
    domain_issuance(value.issuance.as_deref())?;
    if let Some(access_plan) = &value.access_plan {
        domain_access_plan(access_plan)?;
    }
    ordered(&value.uses)?;
    for use_site in &value.uses {
        use_site.owner.validate_resolved()?;
    }
    Ok(())
}

fn domain_issuance(routes: Option<&[PackageReviewDomainEstablishmentRoute]>) -> Result {
    let routes = routes.unwrap_or_default();
    ordered(routes)?;
    for route in routes {
        domain_establishment_route(route)?;
    }
    Ok(())
}

fn domain_establishment_route(route: &PackageReviewDomainEstablishmentRoute) -> Result {
    match route {
        PackageReviewDomainEstablishmentRoute::CheckedRequirement {
            trait_identity,
            requirement_identity,
        }
        | PackageReviewDomainEstablishmentRoute::BoundaryRequirement {
            trait_identity,
            requirement_identity,
        } => owned_pair(trait_identity, requirement_identity),
        PackageReviewDomainEstablishmentRoute::ExactMachine { machine_identity } => {
            machine_identity.validate_resolved()
        }
    }
}

fn domain_access_plan(plan: &PackageReviewDomainAccessPlan) -> Result {
    plan.policy.validate_resolved()?;
    if plan.readers.is_empty() && plan.writers.is_empty() && plan.observations.is_empty() {
        return Err("reviewed domain access plan must retain at least one rule");
    }
    for rules in [&plan.readers, &plan.writers] {
        ordered(rules)?;
        for rule in rules {
            domain_access_caller_rule(rule)?;
        }
    }
    ordered(&plan.observations)?;
    for observation in &plan.observations {
        if observation.field_name.is_empty()
            || observation.case_name.as_deref().is_some_and(str::is_empty)
        {
            return Err("reviewed domain observation has an empty field or case name");
        }
    }
    Ok(())
}

fn domain_access_caller_rule(rule: &PackageReviewDomainAccessCallerRule) -> Result {
    if let PackageReviewDomainAccessRegion::Field {
        case_name,
        field_name,
    } = &rule.region
        && (field_name.is_empty() || case_name.as_deref().is_some_and(str::is_empty))
    {
        return Err("reviewed domain caller rule has an empty field or case name");
    }
    ordered(&rule.callers)?;
    for caller in &rule.callers {
        domain_establishment_route(&caller.route)?;
        if caller.application.as_deref().is_some_and(str::is_empty) {
            return Err("reviewed domain caller has an empty application identity");
        }
    }
    Ok(())
}

pub(super) fn proposition(value: &PackageReviewPropositionShape) -> Result {
    let scope = Scope {
        proposition_binders: &value.binders,
        parameters: value.parameter_types.len(),
        ..super::scope(&[], 0)
    };
    signatures::parameters(&scope, 0)?;
    for binder in &value.binders {
        if let PackageReviewPropositionBinderKind::Const(value) = &binder.kind {
            value_type(value)?;
        }
    }
    for value in &value.parameter_types {
        value_type(value)?;
    }
    match &value.body {
        PackageReviewPublicPropositionBody::Primitive => Ok(()),
    }
}

fn application<'a>(
    identity: &PackageReviewNominalIdentity,
    lifetime_arguments: &[u32],
    arguments: &[PackageReviewTypeIdentity],
    scope: &Scope<'_>,
    api: &'a PackagePolicyPublicApi,
    local_owner: &PackageReviewNominalOwner,
) -> std::result::Result<Option<&'a PackagePolicyTraitShape>, &'static str> {
    identity.validate_resolved()?;
    lifetimes(lifetime_arguments, scope)?;
    for argument in arguments {
        value_type(argument)?;
    }
    if identity.owner != *local_owner {
        return Ok(None);
    }
    let declaration = api
        .traits
        .binary_search_by(|value| value.identity.cmp(identity))
        .ok()
        .map(|index| &api.traits[index])
        .ok_or("public trait application lacks its local declaration")?;
    if lifetime_arguments.len() != declaration.lifetime_parameter_count
        || arguments.len() != declaration.type_parameters.len()
    {
        return Err(
            "internal compiler error: public trait application changed its saved parameter list",
        );
    }
    Ok(Some(declaration))
}

fn evidence(
    value: &PackageReviewEvidenceInterface,
    scope: &Scope<'_>,
    api: &PackagePolicyPublicApi,
    local_owner: &PackageReviewNominalOwner,
) -> Result {
    application(
        &value.trait_identity,
        &value.lifetime_arguments,
        &value.arguments,
        scope,
        api,
        local_owner,
    )?;
    let mut requirements_strictly_ascending = true;
    for (requirement_index, requirement) in value.requirements.iter().enumerate() {
        if requirement_index > 0 {
            let previous_requirement = &value.requirements[requirement_index - 1];
            if requirements_strictly_ascending && previous_requirement < requirement {
                // Strictly ascending requirements guarantee uniqueness in O(1).
            } else if previous_requirement == requirement {
                return Err("public evidence repeats an exact inherited requirement");
            } else {
                requirements_strictly_ascending = false;
                if value.requirements[..requirement_index]
                    .iter()
                    .any(|prior| prior == requirement)
                {
                    return Err("public evidence repeats an exact inherited requirement");
                }
            }
        }
        let declaring_trait = application(
            &requirement.declaring_trait,
            &requirement.declaring_trait_lifetime_arguments,
            &requirement.declaring_trait_arguments,
            scope,
            api,
            local_owner,
        )?;
        if let Some(declaration) = declaring_trait
            && !declaration
                .requirements
                .iter()
                .any(|value| value.identity == requirement.requirement)
        {
            return Err(
                "internal compiler error: public evidence requirement is missing from its saved declaring trait",
            );
        }
    }
    Ok(())
}
