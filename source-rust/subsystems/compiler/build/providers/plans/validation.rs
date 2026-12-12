//! Structured schema-validation errors for `ProviderPlan`, formatted lazily on display.

use std::fmt;

use super::{
    ProviderBinding, ProviderPlan, ServiceProgressEstablishmentRouteKind, ServiceProgressSubject,
    ServiceSynchronousInvocation,
};

struct MethodContext<'a> {
    plan: &'a str,
    trait_name: &'a str,
    method: &'a str,
}

impl fmt::Display for MethodContext<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "plan `{}` schema method `{}::{}`",
            self.plan, self.trait_name, self.method
        )
    }
}

enum PlanValidationError<'a> {
    UnboundMethod {
        plan: &'a str,
        trait_name: &'a str,
        method: &'a str,
    },
    EmptySelectingDeclaration,
    IncompleteExternalRowDeclarations,
    InvalidAppliedReceiverRoster {
        plan: &'a str,
        reason: &'static str,
    },
    EmptySelectionName,
    EmptyBoundarySlotIdentity {
        plan: &'a str,
    },
    EmptyCallingPlanCommitment(MethodContext<'a>),
    EmptyMethodDriftName {
        plan: &'a str,
        trait_name: &'a str,
    },
    MissingRequirementOwner(MethodContext<'a>),
    MissingRequirementIdentity(MethodContext<'a>),
    DuplicateRequirementIdentity {
        plan: &'a str,
        previous_index: usize,
        method_index: usize,
        identity: &'a str,
    },
    ParameterTypeIdentityCountMismatch {
        context: MethodContext<'a>,
        declared: usize,
        retained: usize,
    },
    MissingParameterTypeIdentity {
        context: MethodContext<'a>,
        parameter_index: usize,
    },
    ProgressPremiseWithoutTermination(MethodContext<'a>),
    ProgressPremiseEmptyProfile(MethodContext<'a>),
    ProgressPremiseNoEstablishmentRoute {
        context: MethodContext<'a>,
        profile: &'a str,
    },
    ProgressPremiseMissingRouteIdentity {
        context: MethodContext<'a>,
        profile: &'a str,
    },
    ProgressPremiseNonBoundaryRoute {
        context: MethodContext<'a>,
        profile: &'a str,
    },
    ProgressPremiseDuplicateRoute {
        context: MethodContext<'a>,
        profile: &'a str,
    },
    ProgressPremiseParameterOutOfRange {
        context: MethodContext<'a>,
        index: usize,
        parameter_count: usize,
    },
    ProgressPremiseEmptySubjectProjection(MethodContext<'a>),
    EntryClaimParameterOutOfRange {
        context: MethodContext<'a>,
        parameter_index: usize,
        parameter_count: usize,
    },
    EntryClaimMissingDomain {
        context: MethodContext<'a>,
        parameter_index: usize,
    },
    EntryClaimMissingCarrier {
        context: MethodContext<'a>,
        parameter_index: usize,
    },
    EntryClaimNotBornStrict {
        context: MethodContext<'a>,
        parameter_index: usize,
        domain: &'a str,
    },
    EntryClaimsNotStrictlyIncreasing {
        context: MethodContext<'a>,
        index: usize,
    },
    ResultPresenceDisagrees(MethodContext<'a>),
    ResultMissingTypeIdentity(MethodContext<'a>),
    DomainMembershipInvalid {
        context: MethodContext<'a>,
        reason: &'static str,
    },
    ResultClaimWithoutResult(MethodContext<'a>),
    ResultClaimMissingDomain(MethodContext<'a>),
    ResultClaimNotBornStrict {
        context: MethodContext<'a>,
        domain: &'a str,
    },
    ResultClaimsNotStrictlyIncreasing {
        context: MethodContext<'a>,
        index: usize,
    },
    InvalidServiceReachRow(MethodContext<'a>),
    SynchronousInvocationInvalid {
        context: MethodContext<'a>,
        reason: &'static str,
    },
    DuplicateSelectedRequirement {
        plan: &'a str,
        requirement: &'a str,
    },
    RowMissingDeclaredMethodCoordinate {
        plan: &'a str,
        method: &'a str,
    },
    RowMissingNativeApplicationAbi {
        plan: &'a str,
        method: &'a str,
    },
    RowMissingRequirementIdentity {
        plan: &'a str,
        method: &'a str,
    },
    RowNoncanonicalLifetimePartition {
        plan: &'a str,
        method: &'a str,
    },
    RowFunctionFieldMismatch {
        plan: &'a str,
        method: &'a str,
    },
    RowImportTargetMismatch {
        plan: &'a str,
        method: &'a str,
        import_target: &'a str,
        plan_target: &'a str,
    },
    SyscallNumberOutOfRange {
        trait_name: &'a str,
        method: &'a str,
        number: i64,
    },
    RowIntrinsicMissingMachine {
        plan: &'a str,
        method: &'a str,
    },
    RowNegativeVtableSlot {
        plan: &'a str,
        method: &'a str,
        index: i64,
    },
    TableFieldMissingTable {
        trait_name: &'a str,
        method: &'a str,
    },
    RowTableMissingField {
        plan: &'a str,
        method: &'a str,
    },
    RowCheckedAdapterMissingMachine {
        plan: &'a str,
        method: &'a str,
    },
    CheckedAdapterMissingProviderType {
        machine: &'a str,
        trait_name: &'a str,
        method: &'a str,
    },
    RowCheckedAdapterPackageMismatch {
        plan: &'a str,
        method: &'a str,
    },
    RowBindsUnknownMethod {
        plan: &'a str,
        method: &'a str,
        trait_name: &'a str,
    },
}

impl fmt::Display for PlanValidationError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnboundMethod {
                plan,
                trait_name,
                method,
            } => write!(f, "plan `{plan}` does not bind `{trait_name}::{method}`"),
            Self::EmptySelectingDeclaration => {
                f.write_str("selected provider has an empty selecting declaration")
            }
            Self::IncompleteExternalRowDeclarations => {
                f.write_str("selected provider has incomplete external row declarations")
            }
            Self::InvalidAppliedReceiverRoster { plan, reason } => {
                write!(
                    f,
                    "plan `{plan}` has an invalid applied receiver roster: {reason}"
                )
            }
            Self::EmptySelectionName => f.write_str("provider plan has no exact selection name"),
            Self::EmptyBoundarySlotIdentity { plan } => {
                write!(
                    f,
                    "plan `{plan}` schema has no exact boundary-slot identity"
                )
            }
            Self::EmptyCallingPlanCommitment(ctx) => {
                write!(f, "{ctx} retains an empty calling-plan commitment")
            }
            Self::EmptyMethodDriftName { plan, trait_name } => write!(
                f,
                "plan `{plan}` schema `{trait_name}` has a method with no readable drift name"
            ),
            Self::MissingRequirementOwner(ctx) => {
                write!(f, "{ctx} has no exact requirement owner")
            }
            Self::MissingRequirementIdentity(ctx) => {
                write!(f, "{ctx} has no exact requirement identity")
            }
            Self::DuplicateRequirementIdentity {
                plan,
                previous_index,
                method_index,
                identity,
            } => write!(
                f,
                "plan `{plan}` schema methods at indexes {previous_index} and {method_index} repeat exact requirement identity `{identity}`"
            ),
            Self::ParameterTypeIdentityCountMismatch {
                context,
                declared,
                retained,
            } => write!(
                f,
                "{context} declares {declared} parameters but retains {retained} exact parameter type identities"
            ),
            Self::MissingParameterTypeIdentity {
                context,
                parameter_index,
            } => write!(
                f,
                "{context} parameter {parameter_index} has no exact semantic type identity"
            ),
            Self::ProgressPremiseWithoutTermination(ctx) => {
                write!(
                    f,
                    "{ctx} retains a progress premise without a termination guarantee"
                )
            }
            Self::ProgressPremiseEmptyProfile(ctx) => {
                write!(
                    f,
                    "{ctx} has a progress premise with no exact profile identity"
                )
            }
            Self::ProgressPremiseNoEstablishmentRoute { context, profile } => write!(
                f,
                "{context} progress premise `{profile}` has no authorized establishment route"
            ),
            Self::ProgressPremiseMissingRouteIdentity { context, profile } => write!(
                f,
                "{context} progress premise `{profile}` has an establishment route with no exact requirement identity"
            ),
            Self::ProgressPremiseNonBoundaryRoute { context, profile } => write!(
                f,
                "{context} progress premise `{profile}` has a non-boundary establishment route"
            ),
            Self::ProgressPremiseDuplicateRoute { context, profile } => write!(
                f,
                "{context} progress premise `{profile}` repeats an establishment route"
            ),
            Self::ProgressPremiseParameterOutOfRange {
                context,
                index,
                parameter_count,
            } => write!(
                f,
                "{context} progress premise names out-of-range parameter {index} of {parameter_count}"
            ),
            Self::ProgressPremiseEmptySubjectProjection(ctx) => write!(
                f,
                "{ctx} progress premise has an empty subject projection identity"
            ),
            Self::EntryClaimParameterOutOfRange {
                context,
                parameter_index,
                parameter_count,
            } => write!(
                f,
                "{context} entry claim names out-of-range parameter {parameter_index} of {parameter_count}"
            ),
            Self::EntryClaimMissingDomain {
                context,
                parameter_index,
            } => write!(
                f,
                "{context} entry claim for parameter {parameter_index} has no exact semantic domain identity"
            ),
            Self::EntryClaimMissingCarrier {
                context,
                parameter_index,
            } => write!(
                f,
                "{context} entry claim for parameter {parameter_index} has no exact carrier identity"
            ),
            Self::EntryClaimNotBornStrict {
                context,
                parameter_index,
                domain,
            } => write!(
                f,
                "{context} entry claim for parameter {parameter_index} and domain `{domain}` is not born-strict"
            ),
            Self::EntryClaimsNotStrictlyIncreasing { context, index } => write!(
                f,
                "{context} entry claims are not strictly increasing at indexes {index} and {}",
                index + 1
            ),
            Self::ResultPresenceDisagrees(ctx) => write!(
                f,
                "{ctx} result presence disagrees with its exact result type identity"
            ),
            Self::ResultMissingTypeIdentity(ctx) => {
                write!(f, "{ctx} result has no exact semantic type identity")
            }
            Self::DomainMembershipInvalid { context, reason } => write!(f, "{context} {reason}"),
            Self::ResultClaimWithoutResult(ctx) => {
                write!(f, "{ctx} retains a result claim without a real result")
            }
            Self::ResultClaimMissingDomain(ctx) => {
                write!(
                    f,
                    "{ctx} result claim has no exact semantic domain identity"
                )
            }
            Self::ResultClaimNotBornStrict { context, domain } => {
                write!(
                    f,
                    "{context} result claim for domain `{domain}` is not born-strict"
                )
            }
            Self::ResultClaimsNotStrictlyIncreasing { context, index } => write!(
                f,
                "{context} result claims are not strictly increasing at indexes {index} and {}",
                index + 1
            ),
            Self::InvalidServiceReachRow(ctx) => {
                write!(f, "{ctx} has an invalid service-reach row")
            }
            Self::SynchronousInvocationInvalid { context, reason } => {
                write!(f, "{context}: {reason}")
            }
            Self::DuplicateSelectedRequirement { plan, requirement } => {
                write!(
                    f,
                    "plan `{plan}` repeats selected requirement `{requirement}`"
                )
            }
            Self::RowMissingDeclaredMethodCoordinate { plan, method } => {
                write!(
                    f,
                    "plan `{plan}` row `{method}` has no declared method coordinate"
                )
            }
            Self::RowMissingNativeApplicationAbi { plan, method } => {
                write!(
                    f,
                    "plan `{plan}` row `{method}` has no exact native application ABI"
                )
            }
            Self::RowMissingRequirementIdentity { plan, method } => {
                write!(
                    f,
                    "plan `{plan}` row `{method}` has no exact requirement identity"
                )
            }
            Self::RowNoncanonicalLifetimePartition { plan, method } => write!(
                f,
                "plan `{plan}` row `{method}` has a noncanonical requirement lifetime partition"
            ),
            Self::RowFunctionFieldMismatch { plan, method } => write!(
                f,
                "plan `{plan}` row `{method}` has a function field for another target or requirement"
            ),
            Self::RowImportTargetMismatch {
                plan,
                method,
                import_target,
                plan_target,
            } => write!(
                f,
                "plan `{plan}` row `{method}` normalized import targets `{import_target}`, but the provider plan targets `{plan_target}`"
            ),
            Self::SyscallNumberOutOfRange {
                trait_name,
                method,
                number,
            } => write!(
                f,
                "provider binding `{trait_name}::{method}` has syscall number {number}, but the target syscall plan requires a value in 0..={}",
                u32::MAX
            ),
            Self::RowIntrinsicMissingMachine { plan, method } => write!(
                f,
                "plan `{plan}` row `{method}` compiler intrinsic has no exact realization-machine identity"
            ),
            Self::RowNegativeVtableSlot {
                plan,
                method,
                index,
            } => write!(
                f,
                "plan `{plan}` row `{method}` vtable slot index {index} is negative"
            ),
            Self::TableFieldMissingTable { trait_name, method } => write!(
                f,
                "external leaf for `{trait_name}::{method}` uses a table field, but its first parameter is not a readable borrow of a data declaration"
            ),
            Self::RowTableMissingField { plan, method } => {
                write!(
                    f,
                    "plan `{plan}` row `{method}` table binding has no exact field identity"
                )
            }
            Self::RowCheckedAdapterMissingMachine { plan, method } => write!(
                f,
                "plan `{plan}` row `{method}` checked adapter has no exact machine identity"
            ),
            Self::CheckedAdapterMissingProviderType {
                machine,
                trait_name,
                method,
            } => write!(
                f,
                "checked adapter `{machine}` for `{trait_name}::{method}` has no nominal provider type; attach it as an ordinary checked machine satisfying {trait_name}::{method}` and select that provider for the boundary slot"
            ),
            Self::RowCheckedAdapterPackageMismatch { plan, method } => write!(
                f,
                "plan `{plan}` row `{method}` checked-adapter package identity does not match the realizing package"
            ),
            Self::RowBindsUnknownMethod {
                plan,
                method,
                trait_name,
            } => write!(
                f,
                "plan `{plan}` binds `{method}`, which is not a `{trait_name}` method"
            ),
        }
    }
}

pub(super) fn validate_against_schema(plan: &ProviderPlan) -> Vec<String> {
    collect_plan_errors(plan, true)
        .into_iter()
        .map(|error| error.to_string())
        .collect()
}

pub(super) fn validate_candidate_against_schema(plan: &ProviderPlan) -> Vec<String> {
    collect_plan_errors(plan, false)
        .into_iter()
        .map(|error| error.to_string())
        .collect()
}

fn collect_plan_errors(plan: &ProviderPlan, check_coverage: bool) -> Vec<PlanValidationError<'_>> {
    let mut errors = Vec::new();
    let trait_name = plan
        .schema
        .identity_text(plan.schema.declaration.trait_name);
    if plan
        .provider_declaration
        .as_ref()
        .is_some_and(String::is_empty)
    {
        errors.push(PlanValidationError::EmptySelectingDeclaration);
    }
    if !plan.row_numeric_realizations.is_empty()
        && plan.row_numeric_realizations.len() != plan.rows.len()
    {
        errors.push(PlanValidationError::IncompleteExternalRowDeclarations);
    }
    if let Err(reason) = plan.schema.validate_receiver_applications() {
        errors.push(PlanValidationError::InvalidAppliedReceiverRoster {
            plan: &plan.name,
            reason,
        });
    }
    if plan.name.is_empty() {
        errors.push(PlanValidationError::EmptySelectionName);
    }
    if trait_name.is_empty() {
        errors.push(PlanValidationError::EmptyBoundarySlotIdentity { plan: &plan.name });
    }
    let methods = &plan.schema.declaration.methods;
    let sorted_methods = if methods.len() > 8 {
        let mut indexed: Vec<_> = methods
            .iter()
            .enumerate()
            .map(|(index, method)| (method.requirement_identity, index))
            .collect();
        if !indexed.is_sorted() {
            indexed.sort_unstable();
        }
        indexed
    } else {
        Vec::new()
    };
    let has_any_zero_calling_commitment = plan
        .schema
        .calling_applications
        .iter()
        .any(|application| application.plan.commitment.is_zero());
    for (method_index, method) in methods.iter().enumerate() {
        let context = || MethodContext {
            plan: &plan.name,
            trait_name,
            method: &method.name,
        };
        if has_any_zero_calling_commitment
            && plan.schema.calling_applications.iter().any(|application| {
                application.requirement == method.requirement_identity
                    && application.plan.commitment.is_zero()
            })
        {
            errors.push(PlanValidationError::EmptyCallingPlanCommitment(context()));
        }
        if method.name.is_empty() {
            errors.push(PlanValidationError::EmptyMethodDriftName {
                plan: &plan.name,
                trait_name,
            });
        }
        if method.requirement_owner.is_empty() {
            errors.push(PlanValidationError::MissingRequirementOwner(context()));
        }
        if !method.requirement_identity.is_valid() {
            errors.push(PlanValidationError::MissingRequirementIdentity(context()));
        } else {
            let previous_index = if sorted_methods.is_empty() {
                methods[..method_index].iter().position(|previous| {
                    previous.requirement_identity == method.requirement_identity
                })
            } else {
                let start = first_sorted_method_index(&sorted_methods, method.requirement_identity);
                let first_index = sorted_methods[start].1;
                (first_index < method_index).then_some(first_index)
            };
            if let Some(previous_index) = previous_index {
                errors.push(PlanValidationError::DuplicateRequirementIdentity {
                    plan: &plan.name,
                    previous_index,
                    method_index,
                    identity: plan.schema.identity_text(method.requirement_identity),
                });
            }
        }
        if method.parameter_type_identities.len() != method.parameter_count {
            errors.push(PlanValidationError::ParameterTypeIdentityCountMismatch {
                context: context(),
                declared: method.parameter_count,
                retained: method.parameter_type_identities.len(),
            });
        }
        for (parameter_index, identity) in method.parameter_type_identities.iter().enumerate() {
            if !identity.is_valid() {
                errors.push(PlanValidationError::MissingParameterTypeIdentity {
                    context: context(),
                    parameter_index,
                });
            }
        }
        for premise in &method.termination_premises {
            if !method.terminates_guarantee {
                errors.push(PlanValidationError::ProgressPremiseWithoutTermination(
                    context(),
                ));
            }
            if premise.profile.is_empty() {
                errors.push(PlanValidationError::ProgressPremiseEmptyProfile(context()));
            }
            if premise.establishment_routes.is_empty() {
                errors.push(PlanValidationError::ProgressPremiseNoEstablishmentRoute {
                    context: context(),
                    profile: &premise.profile,
                });
            }
            let mut has_missing_route_identity = false;
            let mut has_non_boundary_route = false;
            for route in &premise.establishment_routes {
                if !route.requirement_identity.is_valid() {
                    has_missing_route_identity = true;
                }
                if route.kind != ServiceProgressEstablishmentRouteKind::BoundaryRequirement {
                    has_non_boundary_route = true;
                }
            }
            if has_missing_route_identity {
                errors.push(PlanValidationError::ProgressPremiseMissingRouteIdentity {
                    context: context(),
                    profile: &premise.profile,
                });
            }
            if has_non_boundary_route {
                errors.push(PlanValidationError::ProgressPremiseNonBoundaryRoute {
                    context: context(),
                    profile: &premise.profile,
                });
            }
            let has_duplicate_route = if premise.establishment_routes.len() <= 1 {
                false
            } else if premise.establishment_routes.len() <= 16 {
                premise
                    .establishment_routes
                    .iter()
                    .enumerate()
                    .any(|(route_index, route)| {
                        premise.establishment_routes[route_index + 1..].contains(route)
                    })
            } else {
                let route_key = |route: &crate::plans::ServiceProgressEstablishmentRoute| {
                    (route.kind, route.requirement_identity)
                };
                if premise
                    .establishment_routes
                    .windows(2)
                    .all(|pair| route_key(&pair[0]) < route_key(&pair[1]))
                {
                    false
                } else {
                    let mut route_keys: Vec<_> =
                        premise.establishment_routes.iter().map(route_key).collect();
                    if !route_keys.is_sorted() {
                        route_keys.sort_unstable();
                    }
                    route_keys.windows(2).any(|pair| pair[0] == pair[1])
                }
            };
            if has_duplicate_route {
                errors.push(PlanValidationError::ProgressPremiseDuplicateRoute {
                    context: context(),
                    profile: &premise.profile,
                });
            }
            if let ServiceProgressSubject::Parameter(index) = premise.subject
                && index >= method.parameter_count
            {
                errors.push(PlanValidationError::ProgressPremiseParameterOutOfRange {
                    context: context(),
                    index,
                    parameter_count: method.parameter_count,
                });
            }
            if premise
                .subject_projections
                .iter()
                .any(|projection| projection.is_empty())
            {
                errors.push(PlanValidationError::ProgressPremiseEmptySubjectProjection(
                    context(),
                ));
            }
        }
        for claim in &method.entry_claims {
            if claim.parameter_index >= method.parameter_count {
                errors.push(PlanValidationError::EntryClaimParameterOutOfRange {
                    context: context(),
                    parameter_index: claim.parameter_index,
                    parameter_count: method.parameter_count,
                });
            }
            if claim.domain.is_empty() {
                errors.push(PlanValidationError::EntryClaimMissingDomain {
                    context: context(),
                    parameter_index: claim.parameter_index,
                });
            }
            if !claim.carrier_identity.is_valid() {
                errors.push(PlanValidationError::EntryClaimMissingCarrier {
                    context: context(),
                    parameter_index: claim.parameter_index,
                });
            }
            if claim.effective_carry != language_core::CarryPolicy::STRICT {
                errors.push(PlanValidationError::EntryClaimNotBornStrict {
                    context: context(),
                    parameter_index: claim.parameter_index,
                    domain: &claim.domain,
                });
            }
        }
        for (index, pair) in method.entry_claims.windows(2).enumerate() {
            let left = (
                pair[0].parameter_index,
                plan.schema
                    .declaration
                    .identities
                    .text(pair[0].carrier_identity),
                pair[0].domain.as_str(),
            );
            let right = (
                pair[1].parameter_index,
                plan.schema
                    .declaration
                    .identities
                    .text(pair[1].carrier_identity),
                pair[1].domain.as_str(),
            );
            if left >= right {
                errors.push(PlanValidationError::EntryClaimsNotStrictlyIncreasing {
                    context: context(),
                    index,
                });
            }
        }
        // Result presence describes the logical declaration, including an
        // empty result. Canonical callable admission owns whether normal
        // completion is possible; opaque type identity presence cannot
        // establish that semantic judgment here.
        if method.has_result == !method.result_type_identity.is_valid() {
            errors.push(PlanValidationError::ResultPresenceDisagrees(context()));
        }
        if method.has_result
            && plan
                .schema
                .declaration
                .identities
                .text(method.result_type_identity)
                .is_empty()
        {
            errors.push(PlanValidationError::ResultMissingTypeIdentity(context()));
        }
        if let Err(reason) = service_surface::ServiceDomainMembership::validate_entries(
            &method.domain_memberships,
            method.parameter_count,
            method.has_result,
        ) {
            errors.push(PlanValidationError::DomainMembershipInvalid {
                context: context(),
                reason,
            });
        }
        for claim in &method.result_claims {
            if !method.has_result || !method.result_type_identity.is_valid() {
                errors.push(PlanValidationError::ResultClaimWithoutResult(context()));
            }
            if claim.domain.is_empty() {
                errors.push(PlanValidationError::ResultClaimMissingDomain(context()));
            }
            if claim.effective_carry != language_core::CarryPolicy::STRICT {
                errors.push(PlanValidationError::ResultClaimNotBornStrict {
                    context: context(),
                    domain: &claim.domain,
                });
            }
        }
        for (index, pair) in method.result_claims.windows(2).enumerate() {
            if pair[0].domain.as_str() >= pair[1].domain.as_str() {
                errors.push(PlanValidationError::ResultClaimsNotStrictlyIncreasing {
                    context: context(),
                    index,
                });
            }
        }
        if method.service_reach.iter().any(|name| name.is_empty())
            || method
                .service_reach
                .windows(2)
                .any(|pair| pair[0] >= pair[1])
        {
            errors.push(PlanValidationError::InvalidServiceReachRow(context()));
        }
        if let Err(reason) = ServiceSynchronousInvocation::validate_entries(
            &method.synchronous_invocations,
            method.parameter_count,
        ) {
            errors.push(PlanValidationError::SynchronousInvocationInvalid {
                context: context(),
                reason,
            });
        }
    }
    if plan.rows.len() > 1
        && !plan
            .rows
            .windows(2)
            .all(|pair| pair[0].requirement_identity < pair[1].requirement_identity)
    {
        let mut stack_buf = [plan.rows[0].requirement_identity; 32];
        let mut heap_buf;
        let selected_requirements: &mut [_] = if plan.rows.len() <= stack_buf.len() {
            for (slot, row) in stack_buf.iter_mut().zip(&plan.rows) {
                *slot = row.requirement_identity;
            }
            &mut stack_buf[..plan.rows.len()]
        } else {
            heap_buf = plan
                .rows
                .iter()
                .map(|row| row.requirement_identity)
                .collect::<Vec<_>>();
            &mut heap_buf
        };
        if !selected_requirements.is_sorted() {
            selected_requirements.sort_unstable();
        }
        for pair in selected_requirements
            .windows(2)
            .filter(|pair| pair[0] == pair[1])
        {
            errors.push(PlanValidationError::DuplicateSelectedRequirement {
                plan: &plan.name,
                requirement: plan.identities.text(pair[0]),
            });
        }
    }
    for row in &plan.rows {
        if !row.declared_requirement_identity.is_valid()
            || plan
                .identities
                .text(row.declared_requirement_identity)
                .is_empty()
        {
            errors.push(PlanValidationError::RowMissingDeclaredMethodCoordinate {
                plan: &plan.name,
                method: &row.method,
            });
        }
        if row.requirement_identity != row.declared_requirement_identity
            && (row.calling_signature.is_none()
                || !matches!(
                    row.binding,
                    ProviderBinding::Import { .. } | ProviderBinding::Syscall { .. }
                ))
        {
            errors.push(PlanValidationError::RowMissingNativeApplicationAbi {
                plan: &plan.name,
                method: &row.method,
            });
        }
        if !row.requirement_identity.is_valid()
            || plan.identities.text(row.requirement_identity).is_empty()
        {
            errors.push(PlanValidationError::RowMissingRequirementIdentity {
                plan: &plan.name,
                method: &row.method,
            });
        }
        if !row.requirement_lifetime_partition.is_empty()
            && application_identity::type_identity::normalize_requirement_lifetime_partition(
                &row.requirement_lifetime_partition,
            ) != row.requirement_lifetime_partition
        {
            errors.push(PlanValidationError::RowNoncanonicalLifetimePartition {
                plan: &plan.name,
                method: &row.method,
            });
        }
        match &row.binding {
            ProviderBinding::FunctionField { evaluated } => {
                if plan.target != evaluated.target().target_name()
                    || evaluated.selector().table.requirement_application
                        != plan.identities.text(row.requirement_identity).as_bytes()
                {
                    errors.push(PlanValidationError::RowFunctionFieldMismatch {
                        plan: &plan.name,
                        method: &row.method,
                    });
                }
            }
            ProviderBinding::Import { evaluated } => {
                let locator = evaluated.locator();
                if plan.target != locator.target().target_name() {
                    errors.push(PlanValidationError::RowImportTargetMismatch {
                        plan: &plan.name,
                        method: &row.method,
                        import_target: locator.target().target_name(),
                        plan_target: &plan.target,
                    });
                }
            }
            ProviderBinding::Syscall { number } => {
                if u32::try_from(*number).is_err() {
                    errors.push(PlanValidationError::SyscallNumberOutOfRange {
                        trait_name,
                        method: &row.method,
                        number: *number,
                    });
                }
            }
            ProviderBinding::CompilerIntrinsic { machine } => {
                if machine.is_empty() {
                    errors.push(PlanValidationError::RowIntrinsicMissingMachine {
                        plan: &plan.name,
                        method: &row.method,
                    });
                }
            }
            ProviderBinding::VtableSlot { index } => {
                if *index < 0 {
                    errors.push(PlanValidationError::RowNegativeVtableSlot {
                        plan: &plan.name,
                        method: &row.method,
                        index: *index,
                    });
                }
            }
            ProviderBinding::VtableField { table, field, .. }
            | ProviderBinding::TableFunction { table, field, .. } => {
                if table.is_empty() {
                    errors.push(PlanValidationError::TableFieldMissingTable {
                        trait_name,
                        method: &row.method,
                    });
                }
                if field.is_empty() {
                    errors.push(PlanValidationError::RowTableMissingField {
                        plan: &plan.name,
                        method: &row.method,
                    });
                }
            }
            ProviderBinding::CheckedAdapter {
                machine_identity,
                machine_package_identity,
            } => {
                if !machine_identity.is_valid() {
                    errors.push(PlanValidationError::RowCheckedAdapterMissingMachine {
                        plan: &plan.name,
                        method: &row.method,
                    });
                }
                if plan.provider_type.is_empty() {
                    errors.push(PlanValidationError::CheckedAdapterMissingProviderType {
                        machine: plan.identity_text(*machine_identity),
                        trait_name,
                        method: &row.method,
                    });
                }
                if *machine_package_identity != plan.origin_package_identity {
                    errors.push(PlanValidationError::RowCheckedAdapterPackageMismatch {
                        plan: &plan.name,
                        method: &row.method,
                    });
                }
            }
        }
    }
    let mut bound_mask: u64 = 0;
    let mut bound_overflow = if check_coverage && methods.len() > 64 {
        vec![false; methods.len()]
    } else {
        Vec::new()
    };
    let schema_identities = &plan.schema.declaration.identities;
    for row in &plan.rows {
        let mut matched = false;
        if row.declared_requirement_identity.is_valid()
            && let Some(req) =
                schema_identities.id_at(plan.identities.text(row.declared_requirement_identity))
        {
            if sorted_methods.is_empty() {
                for (method_index, method) in methods.iter().enumerate() {
                    if method.requirement_identity == req && row.method == method.name {
                        matched = true;
                        if check_coverage {
                            if methods.len() <= 64 {
                                bound_mask |= 1u64 << method_index;
                            } else {
                                bound_overflow[method_index] = true;
                            }
                        }
                    }
                }
            } else {
                let start = first_sorted_method_index(&sorted_methods, req);
                for &(id, method_index) in &sorted_methods[start..] {
                    if id != req {
                        break;
                    }
                    if row.method == methods[method_index].name {
                        matched = true;
                        if check_coverage {
                            if methods.len() <= 64 {
                                bound_mask |= 1u64 << method_index;
                            } else {
                                bound_overflow[method_index] = true;
                            }
                        }
                    }
                }
            }
        }
        if !matched {
            errors.push(PlanValidationError::RowBindsUnknownMethod {
                plan: &plan.name,
                method: &row.method,
                trait_name,
            });
        }
    }
    if check_coverage {
        for (method_index, method) in methods.iter().enumerate() {
            let is_bound = if methods.len() <= 64 {
                (bound_mask & (1u64 << method_index)) != 0
            } else {
                bound_overflow[method_index]
            };
            if !is_bound
                && !plan
                    .schema
                    .identity_text(method.requirement_identity)
                    .contains("$T")
            {
                errors.push(PlanValidationError::UnboundMethod {
                    plan: &plan.name,
                    trait_name,
                    method: &method.name,
                });
            }
        }
    }
    errors
}

fn first_sorted_method_index<K: Ord>(sorted_methods: &[(K, usize)], target: K) -> usize {
    let Some((first_key, _)) = sorted_methods.first() else {
        return 0;
    };
    if *first_key >= target {
        return 0;
    }
    let last_index = sorted_methods.len() - 1;
    if last_index == 0 {
        return 1;
    }
    if sorted_methods[last_index].0 < target {
        return sorted_methods.len();
    }
    if last_index == 1 || sorted_methods[last_index - 1].0 < target {
        return last_index;
    }
    1 + sorted_methods[1..last_index].partition_point(|(key, _)| *key < target)
}
