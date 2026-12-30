// Structural policy consistency validation for `PackagePolicyCallables` and
// each `PackagePolicyCallable`. We verify canonical ordering, package
// ownership, role-to-supply compatibility, authority ceilings (service reach,
// synchronous invocations, suspension/blocking, termination), capability flow
// subset closure, and crash/structural runtime requirements.
//
// Signature telescope, contract, expression, and structural-predicate checks
// are delegated to the sibling `signature*` and `structural` submodules.

// This module checks structural consistency of the inert policy record only;
// it carries no compiler proof obligation or package acceptance authority.

use crate::record::validation::{is_sorted_subset, is_sorted_subset_by, ordered, ordered_by};
use crate::record::{
    PackagePolicyCallable, PackagePolicyCallableRole, PackagePolicyCallables,
    PackagePolicyCrashGuard, PackagePolicyInferredCrash, PackagePolicyMachineParameterContract,
    PackagePolicyServiceReach, PackagePolicyTermination, PackagePolicyTypeParameterKind,
    PackageReviewCallableSupply, PackageReviewCheckedServiceReach, PackageReviewCrashInterface,
    PackageReviewNominalOwner, PackageReviewProgressSubject, PackageReviewSynchronousInvocation,
};
pub(in crate::record) mod signature;
pub(in crate::record) mod signature_contracts;
pub(in crate::record) mod signature_expressions;
mod signature_parameters;
mod structural;

impl PackagePolicyCallables {
    pub(crate) fn validate_canonical_structure(&self) -> Result<(), &'static str> {
        ordered_by(&self.callables, |left, right| {
            left.identity.cmp(&right.identity)
        })?;
        let mut build_callable_count = 0usize;
        for callable in &self.callables {
            if callable.role == PackagePolicyCallableRole::Build {
                build_callable_count += 1;
                if build_callable_count > 1 {
                    return Err("callable policy contains multiple selected builds");
                }
            }
            callable.target_context.validate_canonical_structure()?;
            callable.identity.validate_resolved()?;
            if callable.identity.owner != PackageReviewNominalOwner::Package(self.package) {
                return Err("callable policy contains a foreign-owned callable");
            }
            if callable.role == PackagePolicyCallableRole::PrivateAssumption
                && callable.supply != PackageReviewCallableSupply::AdmissionClaim
            {
                return Err("private assumption role has another callable supply");
            }
            if callable.role == PackagePolicyCallableRole::PrivateExternal
                && callable.supply != PackageReviewCallableSupply::ExternalRealization
            {
                return Err("private external role has another callable supply");
            }
            if callable.role == PackagePolicyCallableRole::PrivateChecked
                && callable.supply != PackageReviewCallableSupply::CheckedBody
            {
                return Err("private checked role has no checked body");
            }
            let boundary_supply = matches!(
                callable.supply,
                PackageReviewCallableSupply::Boundary
                    | PackageReviewCallableSupply::TopLevelRequirement
                    | PackageReviewCallableSupply::AdmissionClaim
            );
            if (callable.role == PackagePolicyCallableRole::Boundary && !boundary_supply)
                || (callable.role == PackagePolicyCallableRole::Public && boundary_supply)
            {
                return Err("callable role differs from its boundary supply classification");
            }
            if matches!(
                callable.role,
                PackagePolicyCallableRole::Public
                    | PackagePolicyCallableRole::Boundary
                    | PackagePolicyCallableRole::PrivateAssumption
                    | PackagePolicyCallableRole::PrivateExternal
            ) && (callable.declared_synchronous_invocations.is_none()
                || callable.declared_may_suspend.is_none()
                || callable.declared_may_block.is_none())
            {
                return Err(
                    "internal compiler error: exported callable policy is missing an authority limit",
                );
            }
            if matches!(
                callable.role,
                PackagePolicyCallableRole::Boundary
                    | PackagePolicyCallableRole::PrivateAssumption
                    | PackagePolicyCallableRole::PrivateExternal
            ) && callable.declared_termination.is_none()
            {
                return Err("bodyless or boundary callable lacks its termination interface");
            }
            if callable.role == PackagePolicyCallableRole::Public
                && !callable.unresolved_installation_reaches.is_empty()
            {
                return Err("ordinary public callable retains unresolved installation authority");
            }
            if (callable.declared_may_suspend == Some(false) && callable.checked_may_suspend)
                || (callable.declared_may_block == Some(false) && callable.checked_may_block)
            {
                return Err("callable behavior exceeds its declared limit");
            }
            match (&callable.checked_service_reach, callable.supply) {
                (
                    PackageReviewCheckedServiceReach::NoCheckedBody,
                    PackageReviewCallableSupply::CheckedBody,
                ) => return Err("checked callable supply has no checked body reach"),
                (PackageReviewCheckedServiceReach::CheckedBody { .. }, supply)
                    if !matches!(
                        supply,
                        PackageReviewCallableSupply::CheckedBody
                            | PackageReviewCallableSupply::Boundary
                    ) =>
                {
                    return Err("bodyless callable supply carries checked body reach");
                }
                _ => {}
            }
            ordered(&callable.conformances)?;
            ordered(&callable.operator_realizations)?;
            ordered(&callable.requirement_realizations)?;
            if !callable.requirement_realizations.is_empty()
                && callable.supply != PackageReviewCallableSupply::CheckedBody
            {
                return Err("checked requirement realization has no checked callable supply");
            }
            signature::validate(callable)?;
            validate(callable)?;
        }
        Ok(())
    }
}

pub(in crate::record) fn service_set(
    values: &[crate::record::PackageReviewServiceIdentity],
) -> Result<(), &'static str> {
    ordered(values)?;
    for value in values {
        value.validate_resolved()?;
    }
    Ok(())
}

// Validates exact authority sets, capability flow closure, termination
// premises, and crash summaries for a single callable. Inferred crash summaries
// are only valid on callables with checked bodies or portable target-family
// heads (`Requirement`) that publish no explicit crash routes.
fn validate(callable: &PackagePolicyCallable) -> Result<(), &'static str> {
    let ceiling = callable.published_service_reach();
    service_set(ceiling)?;
    if matches!(
        callable.declared_service_reach,
        PackagePolicyServiceReach::Inferred(_)
    ) && callable.checked_service_reach.realized() != Some(ceiling)
    {
        return Err("inferred service ceiling differs from the checked body's reach");
    }
    let dependency = &callable.service_reach_dependency;
    service_set(&dependency.concrete)?;
    ordered(&dependency.parameters)?;
    for ordinal in &dependency.parameters {
        match callable
            .type_parameters
            .get(*ordinal as usize)
            .map(|parameter| &parameter.kind)
        {
            Some(PackagePolicyTypeParameterKind::Machine(
                PackagePolicyMachineParameterContract::Nominal { .. },
            )) => {}
            Some(PackagePolicyTypeParameterKind::Machine(
                PackagePolicyMachineParameterContract::Structural(signature),
            )) if signature.type_parameters.is_empty()
                && signature.lifetime_parameter_count == 0 => {}
            _ => return Err("callable service dependency needs an exact callable binder"),
        }
    }
    ordered(&dependency.members)?;
    for member in &dependency.members {
        if !matches!(
            callable
                .type_parameters
                .get(member.parameter as usize)
                .map(|parameter| &parameter.kind),
            Some(
                PackagePolicyTypeParameterKind::Const(_) | PackagePolicyTypeParameterKind::Value(_)
            )
        ) {
            return Err("callable service dependency does not select a record binder");
        }
        member.declaring_trait.validate_resolved()?;
        member.requirement.validate_resolved()?;
        let application = member.trait_application.canonical();
        let owner = &member.declaring_trait;
        if !(owner.matches_unapplied_trait_declaration(application)
            || owner.matches_applied_trait_declaration(application))
            || member.requirement.owner != owner.owner
            || member
                .requirement
                .path
                .rsplit_once("::")
                .map(|(parent, _)| parent)
                != Some(owner.path())
            || member.arguments.iter().any(|argument| {
                application_identity::type_identity::validate_static_argument(argument.canonical())
                    .is_err()
            })
        {
            return Err("callable service dependency has an incomplete member application");
        }
    }
    if !is_sorted_subset(&dependency.concrete, ceiling) {
        return Err("callable service-reach dependency exceeds its conservative bound");
    }
    if let PackageReviewCheckedServiceReach::CheckedBody { realized, concrete } =
        &callable.checked_service_reach
    {
        service_set(realized)?;
        service_set(concrete)?;
        if !is_sorted_subset(realized, ceiling) || !is_sorted_subset(concrete, realized) {
            return Err("callable service reach exceeds its allowed bound");
        }
    }
    ordered(&callable.unresolved_installation_reaches)?;
    for reach in &callable.unresolved_installation_reaches {
        reach.requirement.validate_resolved()?;
        service_set(&reach.upper_bound)?;
    }
    if let Some(ceiling) = &callable.declared_synchronous_invocations {
        invocations(ceiling, callable.parameters.len())?;
    }
    invocations(
        &callable.realized_synchronous_invocations,
        callable.parameters.len(),
    )?;
    for flows in [
        &callable.capability_flows,
        &callable.reachable_capability_flows,
    ] {
        ordered_by(flows, |left, right| left.compare_canonical(right))?;
        for flow in flows {
            flow.capability.validate_resolved()?;
        }
    }
    if !is_sorted_subset_by(
        &callable.capability_flows,
        &callable.reachable_capability_flows,
        |superset_flow, subset_flow| superset_flow.compare_canonical(subset_flow),
    ) {
        return Err("reachable callable flows omit a caller-local checked fact");
    }
    ordered(&callable.mutation.paths)?;
    if callable
        .mutation
        .paths
        .first()
        .is_some_and(String::is_empty)
    {
        return Err("callable mutation contains an empty path");
    }
    if let Some(declared) = &callable.declared_termination {
        progress(callable, declared)?;
    }
    progress(callable, &callable.checked_termination)?;
    let crash = &callable.checked_crash;
    if crash.interface == PackageReviewCrashInterface::InternalInferred
        && (!crash.published.is_empty()
            || callable.supply != PackageReviewCallableSupply::CheckedBody
            || !matches!(
                callable.role,
                PackagePolicyCallableRole::Build | PackagePolicyCallableRole::PrivateChecked
            ))
    {
        return Err(
            "internal compiler error: internal crash interface has an exported or bodyless owner",
        );
    }
    if let PackagePolicyInferredCrash::Complete { causes } = &crash.inferred {
        ordered(causes)?;
        if !matches!(
            callable.supply,
            PackageReviewCallableSupply::CheckedBody | PackageReviewCallableSupply::Requirement
        ) || !crash.published.is_empty()
        {
            return Err("inferred callable crash summary has no checked body-only owner");
        }
    }
    ordered_by(&crash.published, |left, right| left.cause.cmp(&right.cause))?;
    for route in &crash.published {
        ordered(&route.alternative_guards)?;
        if route.alternative_guards.is_empty()
            || (route.alternative_guards.len() != 1
                && matches!(
                    route.alternative_guards.first(),
                    Some(PackagePolicyCrashGuard::Truth)
                ))
        {
            return Err("callable crash route has empty or redundant alternatives");
        }
        for guard in &route.alternative_guards {
            if let PackagePolicyCrashGuard::Expression(expression) = guard {
                signature::expression(expression, callable)?;
            }
        }
    }
    if let Some(requirements) = &crash.structural_runtime_requirements {
        for requirement in requirements {
            structural::validate(requirement, callable.parameters.len(), 0)?;
        }
    }
    Ok(())
}

pub(in crate::record::package::callable_policy::validation) fn invocations(
    values: &[PackageReviewSynchronousInvocation],
    count: usize,
) -> Result<(), &'static str> {
    ordered(values)?;
    for value in values {
        if let Some(service) = value.service() {
            service.validate_resolved()?;
        }
        value
            .validate_parameter(count)
            .map_err(|_| "callable invocation lies outside its parameter telescope")?;
    }
    Ok(())
}

pub(in crate::record::package::callable_policy::validation) fn progress(
    callable: &PackagePolicyCallable,
    guarantee: &PackagePolicyTermination,
) -> Result<(), &'static str> {
    let PackagePolicyTermination::Terminates { premises } = guarantee else {
        return Ok(());
    };
    ordered(premises)?;
    let count = callable.parameters.len();
    for premise in premises {
        premise.profile.validate_resolved()?;
        match &premise.subject {
            PackageReviewProgressSubject::Declaration(declaration) => {
                declaration.validate_resolved()?
            }
            PackageReviewProgressSubject::Parameter(position) if *position as usize >= count => {
                return Err("callable progress subject lies outside its telescope");
            }
            PackageReviewProgressSubject::Parameter(_) => {}
        }
        for projection in &premise.projections {
            projection.validate_resolved()?;
        }
        ordered(&premise.establishment_routes)?;
        for route in &premise.establishment_routes {
            signature::owned_pair(&route.requirement_owner, &route.requirement)?;
        }
    }
    Ok(())
}
