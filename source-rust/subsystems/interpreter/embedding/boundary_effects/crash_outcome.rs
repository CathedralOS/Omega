// Validates host-reported boundary crash outcomes against the declaration's
// sorted crash-route buckets and concrete scalar arguments.

use super::boundary_predicates::closed_guard;
use closed_predicates::{ClosedIntegerEvaluationError, ClosedIntegerEvaluator};
use semantic_vocabulary::{Proposition, PropositionContext, ScalarTerm};
use terminal_psi::{BoundaryMachineDeclaration, CrashCause, CrashRouteGuard};
use terminal_semantics::substitution::substitute_proposition_values;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryCrashOutcomeError {
    InvalidDeclaration,
    InvalidArguments,
    UndeclaredCause,
    GuardFalse,
    UnsupportedGuard,
    GuardEvaluationLimitExceeded,
}

// Relies on `validate_boundary_crash_routes` enforcing strictly ascending
// `cause` order across `buckets`.
fn lookup_crash_route_bucket(
    buckets: &[terminal_psi::CrashRouteBucket],
    cause: CrashCause,
) -> Option<&terminal_psi::CrashRouteBucket> {
    let first = buckets.first()?;
    if cause < first.cause {
        return None;
    }
    if cause == first.cause {
        return Some(first);
    }
    let last_index = buckets.len() - 1;
    if last_index == 0 {
        return None;
    }
    let last = &buckets[last_index];
    if cause > last.cause {
        return None;
    }
    if cause == last.cause {
        return Some(last);
    }
    if last_index <= 1 {
        return None;
    }
    buckets[1..last_index]
        .binary_search_by_key(&cause, |bucket| bucket.cause)
        .ok()
        .map(|offset| &buckets[offset + 1])
}

pub fn validate_boundary_crash_outcome(
    boundary: &BoundaryMachineDeclaration,
    arguments: &[ScalarTerm],
    cause: CrashCause,
) -> Result<(), BoundaryCrashOutcomeError> {
    let truth = Proposition::Truth;
    closed_predicates::check_predicate_evaluation_size(
        boundary
            .crash_routes
            .iter()
            .flat_map(|bucket| &bucket.alternatives)
            .map(|guard| match guard {
                CrashRouteGuard::Truth => &truth,
                CrashRouteGuard::Predicate(predicate) => predicate.proposition(),
            }),
    )
    .map_err(|_| BoundaryCrashOutcomeError::GuardEvaluationLimitExceeded)?;
    validate_boundary_crash_routes(boundary)?;
    if arguments.len() != boundary.scalar_parameters.len()
        || arguments
            .iter()
            .zip(&boundary.scalar_parameters)
            .any(|(argument, expected)| {
                !matches!(
                    argument,
                    ScalarTerm::Boolean(_)
                        | ScalarTerm::Integer { .. }
                        | ScalarTerm::IeeeFloatLiteral(_)
                ) || argument.scalar_type() != *expected
                    || argument.validate().is_err()
            })
    {
        return Err(BoundaryCrashOutcomeError::InvalidArguments);
    }
    let bucket = lookup_crash_route_bucket(&boundary.crash_routes, cause)
        .ok_or(BoundaryCrashOutcomeError::UndeclaredCause)?;
    if bucket.alternatives == [CrashRouteGuard::Truth] {
        return Ok(());
    }
    let parameters = boundary
        .scalar_contract_parameters()
        .ok_or(BoundaryCrashOutcomeError::InvalidArguments)?;
    let substitutions: Vec<_> = parameters
        .iter()
        .zip(arguments)
        .map(|(parameter, argument)| (parameter.id, argument.clone()))
        .collect();
    let mut unsupported = false;
    let mut exhausted = false;
    let mut integers = ClosedIntegerEvaluator::default();
    for guard in &bucket.alternatives {
        let value = match guard {
            CrashRouteGuard::Truth => Ok(Some(true)),
            CrashRouteGuard::Predicate(predicate) => closed_guard(
                &substitute_proposition_values(predicate.proposition(), substitutions.as_slice())
                    .map_err(|_| BoundaryCrashOutcomeError::InvalidDeclaration)?,
                &mut integers,
            ),
        };
        match value {
            Ok(Some(true)) => return Ok(()),
            Ok(Some(false)) => {}
            Ok(None) => unsupported = true,
            Err(ClosedIntegerEvaluationError::ResourceLimitExceeded) => exhausted = true,
        }
    }
    // Precedence: if any alternative hit the evaluation limit or could not be
    // closed, we cannot claim all guards were false because that alternative
    // might have held.
    Err(if exhausted {
        BoundaryCrashOutcomeError::GuardEvaluationLimitExceeded
    } else if unsupported {
        BoundaryCrashOutcomeError::UnsupportedGuard
    } else {
        BoundaryCrashOutcomeError::GuardFalse
    })
}

fn validate_boundary_crash_routes(
    boundary: &BoundaryMachineDeclaration,
) -> Result<(), BoundaryCrashOutcomeError> {
    let mut previous_cause = None;
    for bucket in &boundary.crash_routes {
        if previous_cause.is_some_and(|previous| previous >= bucket.cause)
            || bucket.alternatives.is_empty()
        {
            return Err(BoundaryCrashOutcomeError::InvalidDeclaration);
        }
        previous_cause = Some(bucket.cause);
        let mut previous_guard = None;
        for guard in &bucket.alternatives {
            if previous_guard.is_some_and(|previous| previous >= guard) {
                return Err(BoundaryCrashOutcomeError::InvalidDeclaration);
            }
            match guard {
                CrashRouteGuard::Truth => {
                    if bucket.alternatives.len() != 1 {
                        return Err(BoundaryCrashOutcomeError::InvalidDeclaration);
                    }
                }
                CrashRouteGuard::Predicate(predicate) => {
                    if predicate.proposition().validate().is_err() {
                        return Err(BoundaryCrashOutcomeError::InvalidDeclaration);
                    }
                }
            }
            previous_guard = Some(guard);
        }
    }
    if boundary.crash_routes.is_empty() {
        return Ok(());
    }
    let context = PropositionContext::from_value_types(
        boundary
            .scalar_contract_parameters()
            .ok_or(BoundaryCrashOutcomeError::InvalidDeclaration)?
            .iter()
            .map(|parameter| (parameter.id, parameter.scalar_type)),
    )
    .map_err(|_| BoundaryCrashOutcomeError::InvalidDeclaration)?;
    for predicate in boundary
        .crash_routes
        .iter()
        .flat_map(|bucket| &bucket.alternatives)
        .filter_map(|guard| match guard {
            CrashRouteGuard::Truth => None,
            CrashRouteGuard::Predicate(predicate) => Some(predicate.proposition()),
        })
    {
        if matches!(predicate, Proposition::Truth | Proposition::Falsehood)
            || !predicate.visit_value_ids(|_| {})
            || context.validate(predicate).is_err()
        {
            return Err(BoundaryCrashOutcomeError::InvalidDeclaration);
        }
    }
    Ok(())
}
