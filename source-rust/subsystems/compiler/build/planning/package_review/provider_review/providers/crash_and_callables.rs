//! Match provider crash routes against boundary contracts and assemble
//! reviewed boundary callables and service method policies.

use crate::planning::package_review::declarations::unavailable;
use build_providers::plans::{ServiceMethod, ServiceSchema};
use diagnostics::Diagnostic;
use review_evidence::record::{
    PackagePolicyCallable, PackagePolicyCallableRole, PackagePolicyCrash,
    PackagePolicyInferredCrash, PackagePolicyMutation, PackagePolicyServiceAuthority,
    PackagePolicyServiceMethod, PackagePolicyServiceReachDependency, PackagePolicyServiceSignature,
    PackagePolicyTargetContext, PackagePolicyTermination, PackageReviewCallableSupply,
    PackageReviewCheckedServiceReach, PackageReviewCrashInterface, PackageReviewInstallationReach,
    PackageReviewNominalIdentity, PackageReviewServiceIdentity, PackageReviewSignatureParameter,
    PackageReviewSynchronousInvocation, PackageReviewWriteFrameCompleteness,
};
use terminal_psi::{BoundaryMachineDeclaration, TerminalMachine};

/// Whether every crash guard the provider publishes is one its requirement
/// publishes for the same cause. Proving that a different guard implies the
/// requirement's is left to the checker's refinement goals; the review accepts
/// only a guard it can match exactly.
pub(super) fn crash_routes_within(
    body: &TerminalMachine,
    boundary: &BoundaryMachineDeclaration,
) -> bool {
    let Some(formals) = boundary.scalar_contract_parameters() else {
        return false;
    };
    routes_within(
        CrashNamespace {
            parameter_order: &body.parameter_order,
            scalars: &body.parameters,
            structural: &body.structural_parameters,
            routes: body
                .contract
                .crash_routes
                .iter()
                .chain(body.contract.declared_crash_routes.iter().flatten())
                .collect(),
        },
        CrashNamespace {
            parameter_order: &boundary.parameter_order,
            scalars: &formals,
            structural: &boundary.structural_parameters,
            routes: boundary.crash_routes.iter().collect(),
        },
    )
}

/// One callable's published crash routes and the formals their guards name.
struct CrashNamespace<'a> {
    parameter_order: &'a [terminal_psi::BoundaryParameterKind],
    scalars: &'a [terminal_psi::ValueDeclaration],
    structural: &'a [terminal_psi::StructuralParameterDeclaration],
    routes: Vec<&'a terminal_psi::CrashRouteBucket>,
}

/// Each supplied guard is restated in the required positional namespace first:
/// the supplied scalar and structural formals become the required formals at
/// the same positions. A guard that names anything else is outside the ceiling.
fn routes_within(supplied: CrashNamespace<'_>, required: CrashNamespace<'_>) -> bool {
    use semantic_vocabulary::{Proposition, ScalarTerm};
    use terminal_psi::CrashRouteGuard;
    let unconditional = |cause| {
        required.routes.iter().any(|bucket| {
            bucket.cause == cause && bucket.alternatives.contains(&CrashRouteGuard::Truth)
        })
    };
    let allowed = |cause, guard: &Proposition| {
        unconditional(cause)
            || required
                .routes
                .iter()
                .filter(|bucket| bucket.cause == cause)
                .any(|bucket| {
                    bucket.alternatives.iter().any(|allowed| {
                        matches!(allowed, CrashRouteGuard::Predicate(predicate)
                        if predicate.proposition() == guard)
                    })
                })
    };
    if supplied.parameter_order != required.parameter_order
        || supplied.scalars.len() != required.scalars.len()
        || supplied.structural.len() != required.structural.len()
    {
        return false;
    }
    let has_predicate_guard = supplied.routes.iter().any(|route| {
        route
            .alternatives
            .iter()
            .any(|guard| matches!(guard, CrashRouteGuard::Predicate(_)))
    });
    if !has_predicate_guard {
        if supplied.scalars.len() <= 1 {
            if supplied
                .scalars
                .iter()
                .zip(required.scalars)
                .any(|(source, target)| source.scalar_type != target.scalar_type)
            {
                return false;
            }
        } else {
            let mut scalar_ids: Vec<_> = Vec::with_capacity(supplied.scalars.len());
            for (source, target) in supplied.scalars.iter().zip(required.scalars) {
                if source.scalar_type != target.scalar_type {
                    return false;
                }
                scalar_ids.push(source.id);
            }
            scalar_ids.sort_unstable();
            if scalar_ids.windows(2).any(|pair| pair[0] == pair[1]) {
                return false;
            }
        }
        if supplied.structural.len() <= 1 {
            if supplied
                .structural
                .iter()
                .zip(required.structural)
                .any(|(source, target)| {
                    source.position != target.position
                        || source.structural_type != target.structural_type
                })
            {
                return false;
            }
        } else {
            let mut place_ids: Vec<_> = Vec::with_capacity(supplied.structural.len());
            for (source, target) in supplied.structural.iter().zip(required.structural) {
                if source.position != target.position
                    || source.structural_type != target.structural_type
                {
                    return false;
                }
                place_ids.push(source.place);
            }
            place_ids.sort_unstable();
            if place_ids.windows(2).any(|pair| pair[0] == pair[1]) {
                return false;
            }
        }
        return supplied
            .routes
            .iter()
            .all(|route| route.alternatives.is_empty() || unconditional(route.cause));
    }
    let mut values = Vec::with_capacity(supplied.scalars.len());
    for (source, target) in supplied.scalars.iter().zip(required.scalars) {
        if source.scalar_type != target.scalar_type {
            return false;
        }
        values.push((
            source.id,
            ScalarTerm::Value {
                id: target.id,
                scalar_type: target.scalar_type,
            },
        ));
    }
    if values.len() > 1 {
        values.sort_unstable_by_key(|(id, _)| *id);
        if values.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return false;
        }
    }
    let mut places = Vec::with_capacity(supplied.structural.len());
    for (source, target) in supplied.structural.iter().zip(required.structural) {
        if source.position != target.position || source.structural_type != target.structural_type {
            return false;
        }
        places.push((source.place, (target.place, Vec::new())));
    }
    if places.len() > 1 {
        places.sort_unstable_by_key(|(place, _)| *place);
        if places.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return false;
        }
    }
    let Ok(context) = semantic_vocabulary::PropositionContext::from_value_types_and_places(
        supplied
            .scalars
            .iter()
            .map(|value| (value.id, value.scalar_type)),
        supplied.structural.iter().map(|parameter| {
            (
                parameter.place,
                semantic_vocabulary::StructuralPlaceKind::Parameter {
                    position: parameter.position,
                },
            )
        }),
    ) else {
        return false;
    };
    let restate = |guard: &Proposition| -> Option<Proposition> {
        context.validate(guard).ok()?;
        terminal_semantics::substitution::substitute_proposition_structural_places_with(
            &terminal_semantics::substitution::substitute_proposition_values_with(guard, &|id| {
                lookup_sorted_by_key(&values, &id, |(source, _)| *source)
                    .ok()
                    .map(|position| &values[position].1)
            }),
            &|place| {
                lookup_sorted_by_key(&places, &place, |(source, _)| *source)
                    .ok()
                    .map(|position| &places[position].1)
            },
        )
        .ok()
    };
    supplied.routes.iter().all(|route| {
        route.alternatives.iter().all(|guard| match guard {
            CrashRouteGuard::Truth => unconditional(route.cause),
            CrashRouteGuard::Predicate(predicate) => {
                restate(predicate.proposition()).is_some_and(|guard| allowed(route.cause, &guard))
            }
        })
    })
}

/// The declared parts of a boundary requirement's callable. A boundary has no
/// checked body, so everything a body would add stays empty or opaque.
pub(super) struct BoundaryCallable {
    pub(super) identity: PackageReviewNominalIdentity,
    pub(super) spelling: Option<language_core::OperatorSpelling>,
    pub(super) lifetime_parameter_count: usize,
    pub(super) type_parameters: Vec<review_evidence::record::PackagePolicyTypeParameter>,
    pub(super) conformance_bounds: Vec<review_evidence::record::PackageReviewConformanceBound>,
    pub(super) parameters: Vec<PackageReviewSignatureParameter>,
    pub(super) native_callback_parameters:
        Vec<review_evidence::record::PackageReviewNativeCallbackParameter>,
    pub(super) return_type: Option<review_evidence::record::PackageReviewTypeIdentity>,
    pub(super) contracts: Vec<review_evidence::record::PackageReviewCallableContract>,
    pub(super) reach: Vec<PackageReviewServiceIdentity>,
    /// An installation-bound reach stays unresolved until a provider is installed.
    pub(super) installation: bool,
    pub(super) synchronous_invocations: Vec<PackageReviewSynchronousInvocation>,
    pub(super) may_suspend: bool,
    pub(super) may_block: bool,
    pub(super) termination: PackagePolicyTermination,
    pub(super) published_crash: Vec<review_evidence::record::PackagePolicyCrashRoute>,
}

pub(super) fn boundary_callable(boundary: BoundaryCallable) -> PackagePolicyCallable {
    let BoundaryCallable {
        identity,
        reach,
        installation,
        termination,
        ..
    } = boundary;
    PackagePolicyCallable {
        target_context: PackagePolicyTargetContext::TargetIndependent,
        role: PackagePolicyCallableRole::Boundary,
        unresolved_installation_reaches: installation
            .then(|| PackageReviewInstallationReach {
                requirement: identity.clone(),
                upper_bound: reach.clone(),
            })
            .into_iter()
            .collect(),
        identity,
        supply: PackageReviewCallableSupply::Boundary,
        spelling: boundary.spelling,
        lifetime_parameter_count: boundary.lifetime_parameter_count,
        type_parameters: boundary.type_parameters,
        conformance_bounds: boundary.conformance_bounds,
        parameters: boundary.parameters,
        native_callback_parameters: boundary.native_callback_parameters,
        return_type: boundary.return_type,
        conformances: Vec::new(),
        operator_realizations: Vec::new(),
        requirement_realizations: Vec::new(),
        contracts: boundary.contracts,
        declared_service_reach: Some(reach.clone()),
        service_reach_dependency: PackagePolicyServiceReachDependency {
            concrete: if installation { Vec::new() } else { reach },
            parameters: Vec::new(),
            members: Vec::new(),
        },
        checked_service_reach: PackageReviewCheckedServiceReach::NoCheckedBody,
        declared_synchronous_invocations: Some(boundary.synchronous_invocations),
        realized_synchronous_invocations: Vec::new(),
        capability_flows: Vec::new(),
        reachable_capability_flows: Vec::new(),
        checked_may_suspend: false,
        checked_may_block: false,
        declared_may_suspend: Some(boundary.may_suspend),
        declared_may_block: Some(boundary.may_block),
        declared_termination: Some(termination.clone()),
        checked_termination: termination,
        checked_crash: PackagePolicyCrash {
            interface: PackageReviewCrashInterface::PublishedCeiling,
            published: boundary.published_crash,
            structural_runtime_requirements: None,
            inferred: PackagePolicyInferredCrash::Unknown,
        },
        mutation: PackagePolicyMutation {
            completeness: PackageReviewWriteFrameCompleteness::Opaque,
            paths: Vec::new(),
        },
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn check_requirement_result_lifetimes(
    accepted: &source_compiler::publication::AcceptedTerminalSource,
    signature: &source_compiler::representations::source_state::signature::StateSignature,
    boundary: &BoundaryMachineDeclaration,
    groups: &[terminal_psi::DeclaredResultLifetime],
    count: usize,
    parameters: &[String],
    result: Option<&str>,
    private_owner: Option<semantic_vocabulary::PackageKeyIdentity>,
) -> Result<(), Vec<Diagnostic>> {
    if groups.is_empty() {
        return Ok(());
    }
    let result =
        result.ok_or_else(|| unavailable("a declared result for the boundary lifetime groups"))?;
    let module = accepted.module();
    match terminal_semantics::references::boundary_result_lifetimes_from_signature(
        module, boundary, count, parameters, result,
    ) {
        Ok(declared) => {
            if declared != groups {
                return Err(unavailable(
                    "boundary result lifetime groups matching the declared signature",
                ));
            }
            Ok(())
        }
        Err(
            reason @ ("original public type has an unserved embedded declaration"
            | "original public type has an unserved declared lifetime frontier"),
        ) => {
            if super::reference_outputs::result_lifetimes_retained(
                accepted,
                signature,
                boundary,
                groups,
                private_owner,
            ) || nominal_static_shared_byte_view_groups_match(
                module, boundary, groups, count, parameters,
            ) {
                Ok(())
            } else {
                Err(unavailable(reason))
            }
        }
        Err(reason) => Err(unavailable(reason)),
    }
}

/// Accept input-free caller-chosen shared byte views stored inside a nominal
/// result (such as `BoundaryPlanResult<'reason>`), matching
/// `terminal_semantics::references::declared_results`'s rule for static
/// shared byte views when the requirement takes no borrowed storage.
fn nominal_static_shared_byte_view_groups_match(
    module: &terminal_psi::TerminalModule,
    boundary: &BoundaryMachineDeclaration,
    groups: &[terminal_psi::DeclaredResultLifetime],
    count: usize,
    parameters: &[String],
) -> bool {
    let terminal_psi::BoundaryMachineResult::Structural(output) = &boundary.result else {
        return false;
    };
    if !boundary.has_valid_parameter_order()
        || parameters.len() != boundary.parameter_order.len()
        || count < groups.len()
        || groups
            .iter()
            .any(|group| !group.inputs.is_empty() || group.results.is_empty())
    {
        return false;
    }
    let types = &module.types.structural_types;
    let no_borrowed_inputs = boundary.structural_parameters.iter().all(|parameter| {
        parameter.access == terminal_psi::StructuralAccess::Owned
            && terminal_semantics::borrowed_result_leaves(
                types.iter(),
                parameter.structural_type,
                parameter.multiplicity,
                0,
            )
            .is_ok()
    });
    if !no_borrowed_inputs {
        return false;
    }
    let Ok(leaves) = terminal_semantics::borrowed_result_leaves(
        types.iter(),
        output.structural_type,
        output.multiplicity,
        usize::MAX,
    ) else {
        return false;
    };
    !leaves.is_empty()
        && leaves.iter().all(|leaf| {
            matches!(leaf.kind, terminal_semantics::BorrowedResultLeafKind::View)
                && terminal_semantics::runtime_structural_path_tip(
                    types.iter(),
                    output.structural_type,
                    &leaf.path,
                )
                .is_some_and(|tip| {
                    matches!(
                        tip.shape,
                        terminal_psi::StructuralTypeShape::ByteSequence(
                            terminal_psi::ByteSequenceCarrier::BorrowedView {
                                access: Some(terminal_psi::StructuralAccess::SharedBorrow),
                            }
                        )
                    )
                })
        })
}

/// Project the complete schema once the caller has joined its declaration and
/// authority. Authored providers and target primitives retain the same fields.
pub(in crate::planning::package_review) fn service_method_policy(
    method: &ServiceMethod,
    schema: &ServiceSchema,
    requirement: PackageReviewNominalIdentity,
    requirement_owner: PackageReviewNominalIdentity,
    signature: PackagePolicyServiceSignature,
    authority: PackagePolicyServiceAuthority,
) -> PackagePolicyServiceMethod {
    PackagePolicyServiceMethod {
        completion: method.completion,
        name: method.name.clone(),
        requirement_owner,
        requirement,
        signature,
        authority,
        parameter_count: method.parameter_count,
        parameter_type_identities: method
            .parameter_type_identities
            .iter()
            .map(|identity| schema.identity_text(*identity).to_owned())
            .collect(),
        entry_claims: method.entry_claims.clone(),
        has_result: method.has_result,
        result_type_identity: method
            .has_result
            .then(|| schema.identity_text(method.result_type_identity).to_owned()),
        domain_memberships: method.domain_memberships.clone(),
        result_claims: method.result_claims.clone(),
        service_reach: method.service_reach.clone(),
        synchronous_invocations: method.synchronous_invocations.clone(),
        may_suspend: method.may_suspend,
        may_block: method.may_block,
        admitted_same_stack_bytes: method.admitted_same_stack_bytes,
        terminates_guarantee: method.terminates_guarantee,
        termination_premises: method.termination_premises.clone(),
        identities: schema.declaration.identities.clone(),
        calling: Vec::new(),
    }
}

fn lookup_sorted_by_key<T, K: Ord>(
    slice: &[T],
    target: &K,
    mut key: impl FnMut(&T) -> K,
) -> Result<usize, usize> {
    let Some(first) = slice.first() else {
        return Err(0);
    };
    match key(first).cmp(target) {
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return Err(1);
    }
    match key(&slice[last_index]).cmp(target) {
        std::cmp::Ordering::Equal => Ok(last_index),
        std::cmp::Ordering::Less => Err(slice.len()),
        std::cmp::Ordering::Greater => {
            if last_index == 1 {
                Err(1)
            } else {
                match slice[1..last_index].binary_search_by_key(target, key) {
                    Ok(offset) => Ok(1 + offset),
                    Err(offset) => Err(1 + offset),
                }
            }
        }
    }
}

#[cfg(test)]
mod crash_route_tests {
    use super::{CrashNamespace, routes_within};
    use semantic_vocabulary::{CrashCause, Proposition, ScalarTerm, ScalarType, ValueId};
    use terminal_psi::{
        BoundaryParameterKind, CrashPredicateTerm, CrashRouteBucket, CrashRouteGuard,
        ValueDeclaration,
    };

    fn formal(id: u64) -> ValueDeclaration {
        ValueDeclaration {
            id: ValueId::new(id).unwrap(),
            scalar_type: ScalarType::Boolean,
            qualifications: Default::default(),
        }
    }

    /// Trap when the two named Boolean values are equal.
    fn equal(left: u64, right: u64) -> CrashRouteBucket {
        let value = |id| ScalarTerm::Value {
            id: ValueId::new(id).unwrap(),
            scalar_type: ScalarType::Boolean,
        };
        CrashRouteBucket {
            cause: CrashCause::Trap,
            alternatives: vec![CrashRouteGuard::Predicate(CrashPredicateTerm::new(
                Proposition::Equal(value(left), value(right)),
            ))],
        }
    }

    #[test]
    fn a_supplied_guard_is_within_only_the_same_guard_at_the_same_positions() {
        let order = [BoundaryParameterKind::Scalar; 3];
        let supplied_formals = [formal(5), formal(6), formal(7)];
        let required_formals = [formal(1), formal(2), formal(3)];
        let within = |supplied: &CrashRouteBucket, required: &CrashRouteBucket| {
            routes_within(
                CrashNamespace {
                    parameter_order: &order,
                    scalars: &supplied_formals,
                    structural: &[],
                    routes: vec![supplied],
                },
                CrashNamespace {
                    parameter_order: &order,
                    scalars: &required_formals,
                    structural: &[],
                    routes: vec![required],
                },
            )
        };
        let unconditional = CrashRouteBucket {
            cause: CrashCause::Trap,
            alternatives: vec![CrashRouteGuard::Truth],
        };
        assert!(within(&equal(5, 6), &equal(1, 2)));
        assert!(within(&equal(5, 6), &unconditional));
        assert!(
            !within(&equal(5, 6), &equal(1, 3)),
            "a guard over other formals"
        );
        assert!(
            !within(&equal(9, 6), &equal(1, 2)),
            "a guard over a name that is no formal"
        );
        assert!(!within(&unconditional, &equal(1, 2)));
    }
}
