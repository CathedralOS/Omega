// Structural validation for public static-signature telescopes, machine parameter contracts, and inline evidence slots.

use super::{Result, Scope};
use crate::record::PackagePolicyMachineParameterContract;
use crate::record::PackagePolicyTypeParameter;
use crate::record::PackagePolicyTypeParameterKind;
use crate::record::PackageReviewConformanceBound;
use crate::record::PackageReviewTypeIdentity;
use crate::record::package::callable_policy::validation::signature::depth;
use crate::record::package::callable_policy::validation::signature::lifetimes;
use crate::record::package::callable_policy::validation::signature::owned_pair;
use crate::record::package::callable_policy::validation::signature::text;
use crate::record::package::callable_policy::validation::signature::value_type;
use crate::record::validation::behavior;
use crate::record::validation::contracts;

pub(in crate::record) fn parameters(scope: &Scope<'_>, nesting: usize) -> Result {
    u32::try_from(scope.lifetimes)
        .map_err(|_| "public lifetime telescope exceeds portable width")?;
    u32::try_from(scope.static_count())
        .map_err(|_| "public static telescope exceeds portable width")?;
    for parameter in scope.policy_statics {
        match &parameter.kind {
            PackagePolicyTypeParameterKind::Type => {}
            PackagePolicyTypeParameterKind::Implementation => {}
            PackagePolicyTypeParameterKind::Const(value)
            | PackagePolicyTypeParameterKind::Value(value) => value_type(value)?,
            PackagePolicyTypeParameterKind::Proposition(signature) => {
                for parameter in &signature.parameters {
                    value_type(&parameter.type_identity)?;
                }
            }
            PackagePolicyTypeParameterKind::Machine(contract) => machine(contract, scope, nesting)?,
        }
    }
    Ok(())
}

fn machine(
    contract: &PackagePolicyMachineParameterContract,
    outer: &Scope<'_>,
    nesting: usize,
) -> Result {
    depth(nesting)?;
    let signature = match contract {
        PackagePolicyMachineParameterContract::RequirementIdentity => return Ok(()),
        PackagePolicyMachineParameterContract::Nominal {
            trait_identity,
            requirement_identity,
            trait_arguments,
        } => {
            for argument in trait_arguments {
                value_type(argument)?;
            }
            return owned_pair(trait_identity, requirement_identity);
        }
        PackagePolicyMachineParameterContract::Structural(signature) => signature,
    };
    let mut scope = child(
        outer,
        &signature.type_parameters,
        signature.lifetime_parameter_count,
    )?;
    evidence_parameters(
        &signature.type_parameters,
        &signature.conformance_bounds,
        &scope,
    )?;
    formals(&mut scope, &signature.parameters, |value| {
        (&value.name, &value.type_identity)
    })?;
    result(&mut scope, signature.return_type.as_ref())?;
    parameters(&scope, nesting + 1)?;
    contracts::roster(&signature.contracts, &scope, nesting + 1)?;
    behavior::validate(
        signature.published_crash.as_deref().unwrap_or_default(),
        signature.service_reach.as_deref().unwrap_or_default(),
        &signature.synchronous_invocations,
        &signature.termination,
        &scope,
        nesting + 1,
    )?;
    if signature.service_reach_is_installation_bound && signature.service_reach.is_none() {
        return Err("installation-bound public machine parameter has no declared service limit");
    }
    Ok(())
}

pub(super) fn child<'a>(
    outer: &'a Scope<'a>,
    parameters: &'a [PackagePolicyTypeParameter],
    lifetimes: usize,
) -> std::result::Result<Scope<'a>, &'static str> {
    Ok(Scope {
        outer: Some(outer),
        static_offset: outer.static_count(),
        lifetimes: outer
            .lifetimes
            .checked_add(lifetimes)
            .ok_or("public nested lifetime telescope overflows")?,
        ..super::scope(parameters, 0)
    })
}

pub(super) fn formals<'a, T>(
    scope: &mut Scope<'_>,
    parameters: &'a [T],
    project: impl Fn(&'a T) -> (&'a str, &'a PackageReviewTypeIdentity),
) -> Result {
    // Up to 8 formals we check prior entries inline to avoid allocation; above that we precompute
    // the earliest duplicate index after a fast check for already-sorted parameter names.
    let first_dup_formal = if parameters.len() > 8 {
        let strictly_ascending = parameters
            .windows(2)
            .all(|pair| project(&pair[0]).0 < project(&pair[1]).0);
        if strictly_ascending {
            None
        } else {
            let mut names: Vec<(&'a str, usize)> = parameters
                .iter()
                .enumerate()
                .map(|(parameter_index, parameter)| (project(parameter).0, parameter_index))
                .collect();
            names.sort_unstable();
            let mut earliest: Option<usize> = None;
            for pair in names.windows(2) {
                if pair[0].0 == pair[1].0 {
                    let duplicate_index = pair[1].1;
                    earliest =
                        Some(earliest.map_or(duplicate_index, |best| best.min(duplicate_index)));
                }
            }
            earliest
        }
    } else {
        None
    };
    for (index, parameter) in parameters.iter().enumerate() {
        let (name, identity) = project(parameter);
        text(name)?;
        value_type(identity)?;
        let duplicated = if parameters.len() <= 8 {
            parameters[..index].iter().any(|prior| {
                let (prior_name, _) = project(prior);
                prior_name == name
            })
        } else {
            first_dup_formal == Some(index)
        };
        if duplicated {
            return Err("public signature repeats a formal name");
        }
    }
    scope.parameters = parameters.len();
    Ok(())
}

pub(super) fn result(scope: &mut Scope<'_>, value: Option<&PackageReviewTypeIdentity>) -> Result {
    scope.result = value.is_some();
    if let Some(value) = value {
        value_type(value)?;
    }
    Ok(())
}

pub(in crate::record) fn bounds(
    values: &[PackageReviewConformanceBound],
    scope: &Scope<'_>,
) -> Result {
    let mut next = 0u32;
    for value in values {
        if value.binder_ordinal != next {
            return Err("public conformance binders are not declaration ordered");
        }
        next = next
            .checked_add(1)
            .ok_or("public conformance binder count overflows")?;
        value.trait_identity.validate_resolved()?;
        lifetimes(&value.trait_lifetime_arguments, scope)?;
        for argument in &value.arguments {
            value_type(argument)?;
        }
    }
    Ok(())
}

// Implementation-kind static parameters pair 1:1 in declaration order with their conformance bounds.
pub(in crate::record) fn evidence_parameters(
    parameters: &[PackagePolicyTypeParameter],
    contracts: &[PackageReviewConformanceBound],
    scope: &Scope<'_>,
) -> Result {
    if parameters
        .iter()
        .filter(|parameter| {
            matches!(
                parameter.kind,
                PackagePolicyTypeParameterKind::Implementation
            )
        })
        .count()
        != contracts.len()
    {
        return Err("public implementation slots do not match their conformance contracts");
    }
    bounds(contracts, scope)
}
