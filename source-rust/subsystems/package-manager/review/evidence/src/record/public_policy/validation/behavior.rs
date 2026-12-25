// Structural validation for public API crash routes, service reach, synchronous invocations, and termination premises.

use super::{Result, Scope};
use crate::record::PackagePolicyCrashGuard;
use crate::record::PackagePolicyCrashRoute;
use crate::record::PackagePolicyTermination;
use crate::record::PackageReviewProgressSubject;
use crate::record::PackageReviewSynchronousInvocation;
use crate::record::package::callable_policy::validation::signature::owned_pair;
use crate::record::validation::expressions;
use crate::record::validation::{ordered, ordered_by};

pub(super) fn validate(
    crashes: &[PackagePolicyCrashRoute],
    reaches: &[crate::record::PackageReviewServiceIdentity],
    invocations: &[PackageReviewSynchronousInvocation],
    termination: &PackagePolicyTermination,
    scope: &Scope<'_>,
    nesting: usize,
) -> Result {
    crash(crashes, scope, nesting)?;
    ordered(reaches)?;
    for reach in reaches {
        reach.validate_resolved()?;
    }
    ordered(invocations)?;
    for invocation in invocations {
        if let Some(service) = invocation.service() {
            service.validate_resolved()?;
        }
        invocation
            .validate_parameter(scope.parameters)
            .map_err(|_| "public invocation escapes its explicit value telescope")?;
    }
    if let PackagePolicyTermination::Terminates { premises } = termination {
        ordered(premises)?;
        for premise in premises {
            premise.profile.validate_resolved()?;
            for projection in &premise.projections {
                projection.validate_resolved()?;
            }
            match &premise.subject {
                PackageReviewProgressSubject::Declaration(value) => value.validate_resolved()?,
                PackageReviewProgressSubject::Parameter(ordinal)
                    if (*ordinal as usize) < scope.parameters => {}
                _ => return Err("public progress subject escapes its declaration scope"),
            }
            ordered(&premise.establishment_routes)?;
            for route in &premise.establishment_routes {
                owned_pair(&route.requirement_owner, &route.requirement)?;
            }
        }
    }
    Ok(())
}

pub(super) fn crash(
    routes: &[PackagePolicyCrashRoute],
    scope: &Scope<'_>,
    nesting: usize,
) -> Result {
    ordered_by(routes, |left, right| left.cause.cmp(&right.cause))?;
    // Crash routes guard abnormal exits before any return value exists, so `result` is out of scope.
    let scope = Scope {
        result: false,
        ..*scope
    };
    for route in routes {
        ordered(&route.alternative_guards)?;
        // `alternative_guards` is sorted and `Truth` orders first, so a leading `Truth` alongside
        // other alternatives means those extra guards are redundant.
        if route.alternative_guards.is_empty()
            || (route.alternative_guards.len() != 1
                && matches!(
                    route.alternative_guards.first(),
                    Some(PackagePolicyCrashGuard::Truth)
                ))
        {
            return Err(
                "public crash guard set is empty or has redundant unconditional alternatives",
            );
        }
        for guard in &route.alternative_guards {
            if let PackagePolicyCrashGuard::Expression(value) = guard {
                expressions::expression(value, &scope, nesting)?;
            }
        }
    }
    Ok(())
}
