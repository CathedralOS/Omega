// Projects and validates v82 provider instance requirements (Arm 12),
// boundary application candidates and provider families (Arm 13),
// boundary application demands and public boundary operators (Arm 14),
// checked-provider callback slots (Arm 16), and contractual deferred
// callback reach vs unresolved computed calls (Arm 17).

use super::super::declarations::unavailable;
use super::providers::parse_exact_nominal_identity;
use diagnostics::Diagnostic;
use review_evidence::record::*;
use semantic_vocabulary::{BoundaryMachineId, MachineId, PackageKeyIdentity};
use target::TargetProfile;
use terminal_psi::{
    BoundaryApplication, BoundaryApplicationArgument, BoundaryOperatorRequirement,
    ProviderCandidateConformance, RequiredProviderInstance, TerminalCallbackApplication,
    TerminalIdentityIndex, TerminalModule,
};

/// Canonical v82 projections for Arms 13 and 14 (`selected_providers.families`,
/// `boundary_applications.demands`, and `boundary_applications.realizations`).
#[derive(Debug, Default)]
pub(in crate::planning::package_review) struct ProjectedBoundaryApplications {
    pub families: Vec<PackagePolicyProviderFamily>,
    pub demands: Vec<PackagePolicyBoundaryApplicationDemand>,
    pub realizations: Vec<PackagePolicyBoundaryApplicationRealization>,
}

/// Arm 12: Verifies every `RequiredProviderInstance` in
/// `module.interfaces.provider_instance_requirements` against admitted applied
/// provider rows in `selected_plans` (checking `declaration_application`,
/// `receiving_application`, and `receiving_region_arguments`). Fails closed if
/// any required instance has no matching admitted applied provider row.
pub(in crate::planning::package_review) fn verify_provider_instance_requirements(
    module: &TerminalModule,
    selected_plans: &[PackagePolicyProviderPlan],
) -> Result<(), Vec<Diagnostic>> {
    for obligations in &module.interfaces.provider_instance_requirements {
        for required in &obligations.required_instances {
            if !required_provider_instance_is_admitted(module, selected_plans, required) {
                return Err(unavailable("provider instance requirements"));
            }
        }
    }
    Ok(())
}

fn required_provider_instance_is_admitted(
    module: &TerminalModule,
    selected_plans: &[PackagePolicyProviderPlan],
    required: &RequiredProviderInstance,
) -> bool {
    let Some(required_requirement) = non_empty_identity(module, required.requirement_identity)
    else {
        return false;
    };
    let declaration_application = if required.declaration_application.is_absent() {
        None
    } else {
        let Some(text) = non_empty_identity(module, required.declaration_application) else {
            return false;
        };
        Some(text)
    };
    let receiving_application = if required.receiving_application.is_absent() {
        None
    } else {
        let Some(text) = non_empty_identity(module, required.receiving_application) else {
            return false;
        };
        Some(text)
    };
    let candidate_identity = if required.candidate_identity.is_absent() {
        None
    } else {
        let Some(text) = non_empty_identity(module, required.candidate_identity) else {
            return false;
        };
        Some(text)
    };
    for &region in &required.receiving_region_arguments {
        if !region.is_absent() && non_empty_identity(module, region).is_none() {
            return false;
        }
    }

    selected_plans.iter().any(|plan| {
        plan.rows.iter().any(|row| {
            let requirement_matches = requirement_identity_matches(row, required_requirement);
            if !requirement_matches {
                return false;
            }
            let matching_candidate = module.interfaces.provider_candidates.iter().find(|cand| {
                candidate_matches_required_and_plan(module, cand, required, plan, row)
            });

            if !required.receiving_region_arguments.is_empty() && matching_candidate.is_none() {
                return false;
            }

            let declaration_matches = match declaration_application {
                None => true,
                Some(expected) => {
                    row.requirement_application.as_deref() == Some(expected)
                        || plan
                            .schema_application
                            .as_ref()
                            .is_some_and(|app| app.canonical == expected)
                        || matching_candidate.is_some()
                }
            };
            if !declaration_matches {
                return false;
            }

            let receiving_matches = match receiving_application {
                None => true,
                Some(expected) => {
                    plan.schema_application
                        .as_ref()
                        .is_some_and(|app| app.canonical == expected)
                        || plan.schema_declaration.path == expected
                        || matching_candidate.is_some()
                }
            };
            if !receiving_matches {
                return false;
            }

            match candidate_identity {
                None => true,
                Some(expected) => {
                    row.realization.as_ref().is_some_and(|real| {
                        real.path == expected || short_path(&real.path) == short_path(expected)
                    }) || plan.provider_type == expected
                        || matching_candidate.is_some()
                }
            }
        })
    })
}

fn candidate_matches_required_and_plan(
    module: &TerminalModule,
    candidate: &ProviderCandidateConformance,
    required: &RequiredProviderInstance,
    plan: &PackagePolicyProviderPlan,
    row: &PackagePolicyProviderRow,
) -> bool {
    let req_ok = identity_text_matches(
        module,
        candidate.requirement_identity,
        required.requirement_identity,
    );
    let cand_ok = required.candidate_identity.is_absent()
        || identity_text_matches(
            module,
            candidate.candidate_identity,
            required.candidate_identity,
        );
    let decl_ok = required.declaration_application.is_absent()
        || identity_text_matches(
            module,
            candidate.declaration_application,
            required.declaration_application,
        );
    let recv_ok = required.receiving_application.is_absent()
        || identity_text_matches(
            module,
            candidate.receiving_application,
            required.receiving_application,
        );
    let regions_ok = candidate.receiving_region_arguments == required.receiving_region_arguments;
    if !(req_ok && cand_ok && decl_ok && recv_ok && regions_ok) {
        return false;
    }
    let plan_provider_ok = module
        .identities
        .text(candidate.provider_identity)
        .is_some_and(|provider_text| {
            plan.provider_type == provider_text
                || short_path(&plan.provider_type) == short_path(provider_text)
                || plan.provider_type_declaration.as_ref().is_some_and(|decl| {
                    decl.path == provider_text
                        || short_path(&decl.path) == short_path(provider_text)
                })
        });
    let row_req_ok = module
        .identities
        .text(candidate.requirement_identity)
        .is_some_and(|req_text| requirement_identity_matches(row, req_text));
    plan_provider_ok && row_req_ok
}

fn identity_text_matches(
    module: &TerminalModule,
    left: TerminalIdentityIndex,
    right: TerminalIdentityIndex,
) -> bool {
    if left == right {
        return true;
    }
    match (module.identities.text(left), module.identities.text(right)) {
        (Some(left_text), Some(right_text)) => left_text == right_text,
        _ => false,
    }
}

fn non_empty_identity(module: &TerminalModule, index: TerminalIdentityIndex) -> Option<&str> {
    if index.is_absent() {
        return None;
    }
    let text = module.identities.text(index)?;
    (!text.is_empty()).then_some(text)
}

fn short_path(path: &str) -> &str {
    let trimmed = path.split('<').next().unwrap_or(path);
    trimmed.rsplit("::").next().unwrap_or(trimmed)
}

fn requirement_identity_matches(row: &PackagePolicyProviderRow, expected: &str) -> bool {
    if row.requirement.path == expected || row.requirement_application.as_deref() == Some(expected)
    {
        return true;
    }
    let row_tail = row
        .requirement
        .path
        .rsplit_once("::")
        .map(|(_, method)| method);
    let expected_tail = expected.rsplit_once("::").map(|(_, method)| method);
    if let (Some(r_method), Some(e_method)) = (row_tail, expected_tail) {
        return r_method == e_method
            && (row.requirement.path.ends_with(expected)
                || expected.ends_with(&row.requirement.path));
    }
    false
}

/// Arms 13 & 14: Projects `module.interfaces.boundary_application_candidates`
/// and `module.interfaces.boundary_application_demands` into canonical v82
/// `selected_providers.families`, `boundary_applications.realizations`, and
/// `boundary_applications.demands`, failing closed on any unprojected candidate,
/// unresolved demand, missing operator declaration, or out-of-bounds plan index.
pub(in crate::planning::package_review) fn project_boundary_applications(
    module: &TerminalModule,
    package: PackageKeyIdentity,
    target: TargetProfile,
    selected_plans: &[PackagePolicyProviderPlan],
    callables: &[PackagePolicyCallable],
    public_operators: &[PackagePolicyOperatorShape],
    default_provider_paths: &[&str],
) -> Result<ProjectedBoundaryApplications, Vec<Diagnostic>> {
    let mut realizations = Vec::new();
    let mut family_keys: Vec<(
        PackageReviewNominalIdentity,
        PackageReviewNominalIdentity,
        PackageReviewProviderSelectionAuthority,
    )> = Vec::new();

    // Arm 13: project active target boundary application candidates into
    // `boundary_applications.realizations` and `selected_providers.families`.
    for candidate in &module.interfaces.boundary_application_candidates {
        if let Some(candidate_target) = candidate.target.as_deref()
            && candidate_target != target.target_name()
        {
            continue;
        }
        let coordinate = resolve_operator_coordinate(module, package, &candidate.requirement)
            .ok_or_else(|| unavailable("boundary application candidates"))?;
        let application = project_closed_boundary_application(module, &candidate.application)
            .ok_or_else(|| unavailable("boundary application candidates"))?;

        let (plan_index, row) = find_matching_plan_row(
            module,
            selected_plans,
            &coordinate,
            candidate.selection_identity,
        )
        .ok_or_else(|| unavailable("boundary application candidates"))?;
        let selected_plan_index = u32::try_from(plan_index)
            .map_err(|_| unavailable("boundary application candidates"))?;
        let requirement_identity = row.requirement.path.clone();
        if !coordinate.matches_policy_requirement(&requirement_identity) {
            return Err(unavailable("boundary application candidates"));
        }

        let realization = match (&row.binding, &application) {
            (
                PackagePolicyProviderBinding::CompilerIntrinsic { .. },
                PackageReviewBoundaryApplication::Empty,
            ) => {
                let execution = row
                    .compiler_intrinsic_execution
                    .ok_or_else(|| unavailable("boundary application candidates"))?;
                PackagePolicyBoundaryRealization::ExactCompilerIntrinsic { execution }
            }
            (PackagePolicyProviderBinding::CheckedAdapter { .. }, _)
                if row.compiler_intrinsic_execution.is_none() =>
            {
                let declaration = row
                    .realization
                    .clone()
                    .ok_or_else(|| unavailable("boundary application candidates"))?;
                let body_raw = non_empty_identity(module, candidate.body.machine.identity())
                    .ok_or_else(|| unavailable("boundary application candidates"))?;
                let body_identity = parse_exact_nominal_identity(body_raw).unwrap_or_else(|| {
                    PackageReviewNominalIdentity {
                        owner: declaration.owner,
                        path: body_raw.to_owned(),
                    }
                });
                if body_identity.owner != declaration.owner {
                    return Err(unavailable("boundary application candidates"));
                }
                match application {
                    PackageReviewBoundaryApplication::Empty => {
                        PackagePolicyBoundaryRealization::NongenericCheckedBody {
                            declaration,
                            realization: body_identity,
                        }
                    }
                    PackageReviewBoundaryApplication::Exact(_) => {
                        PackagePolicyBoundaryRealization::SpecializedCheckedBody {
                            declaration,
                            template: body_identity,
                        }
                    }
                }
            }
            _ => return Err(unavailable("boundary application candidates")),
        };

        let plan = &selected_plans[plan_index];
        if let Some(provider_decl) = &plan.provider_type_declaration {
            let authority = if default_provider_paths.iter().any(|path| {
                *path == provider_decl.path || short_path(path) == short_path(&provider_decl.path)
            }) {
                PackageReviewProviderSelectionAuthority::TargetDefault
            } else {
                PackageReviewProviderSelectionAuthority::BuildOverride
            };
            let key = (
                plan.schema_declaration.clone(),
                provider_decl.clone(),
                authority,
            );
            if !family_keys.contains(&key) {
                family_keys.push(key);
            }
        }

        realizations.push(PackagePolicyBoundaryApplicationRealization {
            operator_coordinate: coordinate,
            requirement_identity,
            application,
            selected_plan_index,
            realization,
        });
    }

    realizations.sort_by(|left, right| left.application_key().cmp(&right.application_key()));
    let mut deduped_realizations: Vec<PackagePolicyBoundaryApplicationRealization> =
        Vec::with_capacity(realizations.len());
    for entry in realizations {
        if let Some(previous) = deduped_realizations.last()
            && previous.application_key() == entry.application_key()
        {
            if previous == &entry {
                continue;
            }
            return Err(unavailable("boundary application candidates"));
        }
        deduped_realizations.push(entry);
    }

    // Build canonical `PackagePolicyProviderFamily` entries covering EVERY row of
    // every matching selected plan for `(family_identity, provider_type_declaration)`.
    let mut families = Vec::with_capacity(family_keys.len());
    for (family_identity, provider_type_declaration, authority) in family_keys {
        let mut coordinates = Vec::new();
        for (plan_index, plan) in selected_plans.iter().enumerate() {
            if plan.schema_declaration == family_identity
                && plan.provider_type_declaration.as_ref() == Some(&provider_type_declaration)
            {
                let plan_index_u32 = u32::try_from(plan_index)
                    .map_err(|_| unavailable("boundary application candidates"))?;
                for row in &plan.rows {
                    if row.requirement.owner != family_identity.owner {
                        return Err(unavailable("boundary application candidates"));
                    }
                    coordinates.push(PackagePolicyProviderFamilyCoordinate {
                        requirement_identity: row.requirement.path.clone(),
                        operator_declaration: family_identity.clone(),
                        plan_index: plan_index_u32,
                    });
                }
            }
        }
        if coordinates.is_empty() {
            return Err(unavailable("boundary application candidates"));
        }
        coordinates.sort_by(|left, right| {
            (&left.requirement_identity, &left.operator_declaration)
                .cmp(&(&right.requirement_identity, &right.operator_declaration))
        });
        if coordinates.windows(2).any(|pair| {
            (&pair[0].requirement_identity, &pair[0].operator_declaration)
                == (&pair[1].requirement_identity, &pair[1].operator_declaration)
        }) {
            return Err(unavailable("boundary application candidates"));
        }
        families.push(PackagePolicyProviderFamily {
            family_identity,
            provider_type_declaration,
            target,
            authority,
            coverage: PackageReviewProviderFamilyCoverage::CompleteDeclarationFamily,
            coordinates,
        });
    }
    families.sort_by(|left, right| {
        (
            &left.family_identity,
            &left.provider_type_declaration,
            left.target.target_name(),
            left.authority,
            left.coverage,
        )
            .cmp(&(
                &right.family_identity,
                &right.provider_type_declaration,
                right.target.target_name(),
                right.authority,
                right.coverage,
            ))
    });

    // Arm 14: project `module.interfaces.boundary_application_demands`.
    let mut demands = Vec::new();
    for demand in &module.interfaces.boundary_application_demands {
        let owner_machine = find_unique_operation_owner(module, demand.terminal_operation())
            .ok_or_else(|| unavailable("boundary application demands"))?;
        let coordinate = resolve_operator_coordinate(module, package, demand.requirement())
            .ok_or_else(|| unavailable("boundary application demands"))?;

        if let Some(symbolic_args) = extract_symbolic_demand_arguments(module, demand.application())
        {
            let producer = find_public_checked_producer(module, package, owner_machine, callables)
                .ok_or_else(|| unavailable("boundary application demands"))?;
            for argument in &symbolic_args {
                let PackageReviewSymbolicBoundaryApplicationArgument::TypeBinder {
                    producer_binder_ordinal,
                    ..
                } = argument;
                if !producer
                    .type_parameters
                    .get(*producer_binder_ordinal as usize)
                    .is_some_and(|parameter| {
                        matches!(parameter.kind, PackagePolicyTypeParameterKind::Type)
                    })
                {
                    return Err(unavailable("boundary application demands"));
                }
            }
            if coordinate.identity.owner == PackageReviewNominalOwner::Package(package) {
                let Some(operator) = public_operators
                    .iter()
                    .find(|operator| operator.coordinate == coordinate)
                else {
                    return Err(unavailable("boundary application demands"));
                };
                if !operator.is_boundary || operator.type_parameters.len() != symbolic_args.len() {
                    return Err(unavailable("boundary application demands"));
                }
                for argument in &symbolic_args {
                    let PackageReviewSymbolicBoundaryApplicationArgument::TypeBinder {
                        requirement_binder_ordinal,
                        ..
                    } = argument;
                    if !operator
                        .type_parameters
                        .get(*requirement_binder_ordinal as usize)
                        .is_some_and(|parameter| {
                            matches!(parameter.kind, PackagePolicyTypeParameterKind::Type)
                        })
                    {
                        return Err(unavailable("boundary application demands"));
                    }
                }
            }
            demands.push(PackagePolicyBoundaryApplicationDemand {
                operator_coordinate: coordinate,
                producer_callable: producer.identity.clone(),
                arguments: symbolic_args,
            });
        } else {
            // Closed demand: must match a projected realization or admitted plan row.
            let closed_app = project_closed_boundary_application(module, demand.application())
                .ok_or_else(|| unavailable("boundary application demands"))?;
            let satisfied_by_realization = deduped_realizations.iter().any(|realization| {
                realization.operator_coordinate == coordinate
                    && realization.application == closed_app
            });
            let satisfied_by_plan = find_matching_plan_row(
                module,
                selected_plans,
                &coordinate,
                TerminalIdentityIndex::ABSENT,
            )
            .is_some();
            if !satisfied_by_realization && !satisfied_by_plan {
                return Err(unavailable("boundary application demands"));
            }
        }
    }

    demands.sort();
    demands.dedup();

    Ok(ProjectedBoundaryApplications {
        families,
        demands,
        realizations: deduped_realizations,
    })
}

fn resolve_operator_coordinate(
    module: &TerminalModule,
    package: PackageKeyIdentity,
    requirement: &BoundaryOperatorRequirement,
) -> Option<PackageReviewOperatorCoordinate> {
    let raw_decl = non_empty_identity(module, requirement.declaration().identity())?;
    let identity = parse_exact_nominal_identity(raw_decl).unwrap_or_else(|| {
        let owner = PackageReviewNominalOwner::Package(requirement.package().unwrap_or(package));
        PackageReviewNominalIdentity {
            owner,
            path: raw_decl.to_owned(),
        }
    });
    let overload = requirement.overload();
    if overload.is_empty() {
        return None;
    }
    let (parameter_dispatch, result_dispatch) = parse_operator_overload_dispatch(overload)?;
    Some(PackageReviewOperatorCoordinate {
        identity,
        parameter_dispatch,
        result_dispatch,
    })
}

fn parse_operator_overload_dispatch(overload: &str) -> Option<(String, String)> {
    if let Some((params, result)) = overload.split_once("->") {
        let params = params.trim();
        if params.is_empty() {
            return None;
        }
        return Some((params.to_owned(), result.trim().to_owned()));
    }
    Some((overload.to_owned(), String::new()))
}

fn project_closed_boundary_application(
    module: &TerminalModule,
    application: &BoundaryApplication,
) -> Option<PackageReviewBoundaryApplication> {
    match application {
        BoundaryApplication::Empty => Some(PackageReviewBoundaryApplication::Empty),
        BoundaryApplication::Exact(arguments) => {
            if arguments.is_empty() {
                return None;
            }
            let mut projected = Vec::with_capacity(arguments.len());
            for (ordinal, argument) in arguments.iter().enumerate() {
                if usize::try_from(argument.binder_ordinal()).ok() != Some(ordinal) {
                    return None;
                }
                match argument {
                    BoundaryApplicationArgument::Type {
                        binder_ordinal,
                        type_identity,
                    } => {
                        let canonical = non_empty_identity(module, type_identity.identity())?;
                        projected.push(PackageReviewBoundaryApplicationArgument::Type {
                            binder_ordinal: *binder_ordinal,
                            type_identity: PackageReviewTypeIdentity {
                                canonical: canonical.to_owned(),
                            },
                        });
                    }
                    BoundaryApplicationArgument::Const {
                        binder_ordinal,
                        declared_carrier,
                        value_type,
                        value_encoding,
                    } => {
                        let carrier = non_empty_identity(module, declared_carrier.identity())?;
                        if value_type.is_empty() || value_encoding.is_empty() {
                            return None;
                        }
                        projected.push(PackageReviewBoundaryApplicationArgument::Const {
                            binder_ordinal: *binder_ordinal,
                            declared_carrier: PackageReviewTypeIdentity {
                                canonical: carrier.to_owned(),
                            },
                            value_type: value_type.to_string(),
                            value_encoding: value_encoding.to_string(),
                        });
                    }
                }
            }
            Some(PackageReviewBoundaryApplication::Exact(projected))
        }
    }
}

fn parse_symbolic_type_binder_ordinal(canonical: &str) -> Option<u32> {
    if let Some(inner) = canonical
        .strip_prefix("type-binder(")
        .and_then(|rest| rest.strip_suffix(')'))
    {
        return inner.parse::<u32>().ok();
    }
    if let Some(inner) = canonical
        .strip_prefix("binder(")
        .and_then(|rest| rest.strip_suffix(')'))
    {
        return inner.parse::<u32>().ok();
    }
    None
}

fn extract_symbolic_demand_arguments(
    module: &TerminalModule,
    application: &BoundaryApplication,
) -> Option<Vec<PackageReviewSymbolicBoundaryApplicationArgument>> {
    let BoundaryApplication::Exact(arguments) = application else {
        return None;
    };
    if arguments.is_empty() {
        return None;
    }
    let mut symbolic = Vec::with_capacity(arguments.len());
    for (ordinal, argument) in arguments.iter().enumerate() {
        let BoundaryApplicationArgument::Type {
            binder_ordinal,
            type_identity,
        } = argument
        else {
            return None;
        };
        if usize::try_from(*binder_ordinal).ok() != Some(ordinal) {
            return None;
        }
        let canonical = non_empty_identity(module, type_identity.identity())?;
        let producer_binder_ordinal = parse_symbolic_type_binder_ordinal(canonical)?;
        symbolic.push(
            PackageReviewSymbolicBoundaryApplicationArgument::TypeBinder {
                requirement_binder_ordinal: *binder_ordinal,
                producer_binder_ordinal,
            },
        );
    }
    Some(symbolic)
}

fn find_matching_plan_row<'a>(
    module: &TerminalModule,
    selected_plans: &'a [PackagePolicyProviderPlan],
    coordinate: &PackageReviewOperatorCoordinate,
    selection_identity: TerminalIdentityIndex,
) -> Option<(usize, &'a PackagePolicyProviderRow)> {
    let selection_text = if selection_identity.is_absent() {
        None
    } else {
        non_empty_identity(module, selection_identity)
    };
    let mut matched = None;
    for (plan_index, plan) in selected_plans.iter().enumerate() {
        if plan.schema_declaration != coordinate.identity {
            continue;
        }
        if let Some(expected_provider) = selection_text {
            let provider_ok = plan.provider_type == expected_provider
                || short_path(&plan.provider_type) == short_path(expected_provider)
                || plan.provider_type_declaration.as_ref().is_some_and(|decl| {
                    decl.path == expected_provider
                        || short_path(&decl.path) == short_path(expected_provider)
                });
            if !provider_ok {
                continue;
            }
        }
        for row in &plan.rows {
            if row.requirement.owner == coordinate.identity.owner
                && coordinate.matches_policy_requirement(&row.requirement.path)
            {
                if matched.is_some() {
                    return None;
                }
                matched = Some((plan_index, row));
            }
        }
    }
    matched
}

fn find_unique_operation_owner(
    module: &TerminalModule,
    operation_id: semantic_vocabulary::OperationId,
) -> Option<MachineId> {
    let mut owner = None;
    for machine in &module.machines {
        if machine.operations().any(|op| op.id == operation_id)
            && owner.replace(machine.id).is_some()
        {
            return None;
        }
    }
    owner
}

fn find_public_checked_producer<'a>(
    module: &TerminalModule,
    package: PackageKeyIdentity,
    machine_id: MachineId,
    callables: &'a [PackagePolicyCallable],
) -> Option<&'a PackagePolicyCallable> {
    let machine = module.machine(machine_id)?;
    let decl = machine.declaration.as_ref()?;
    let raw_name = non_empty_identity(module, decl.machine.identity())?;
    let expected =
        parse_exact_nominal_identity(raw_name).unwrap_or_else(|| PackageReviewNominalIdentity {
            owner: PackageReviewNominalOwner::Package(package),
            path: raw_name.to_owned(),
        });
    callables.iter().find(|callable| {
        callable.role == PackagePolicyCallableRole::Public
            && callable.supply == PackageReviewCallableSupply::CheckedBody
            && (callable.identity == expected
                || (callable.identity.owner == expected.owner
                    && short_path(&callable.identity.path) == short_path(&expected.path)))
    })
}

/// Arm 16: Collects local private callback body `MachineId`s referenced by
/// admitted `module.interfaces.callback_applications` that are not yet retained
/// in `retained` or `checked_helpers`, so `policy.rs` can verify and retain
/// them in `checked_helpers`.
pub(in crate::planning::package_review) fn unretained_callback_body_machines(
    module: &TerminalModule,
    retained: &[MachineId],
    checked_helpers: &[MachineId],
) -> Vec<MachineId> {
    let mut extra = Vec::new();
    for application in &module.interfaces.callback_applications {
        if !application.entry_admitted {
            continue;
        }
        let registrar_reviewed = retained.contains(&application.registrar_machine)
            || checked_helpers.contains(&application.registrar_machine);
        if !registrar_reviewed {
            continue;
        }
        for body in &module.machines {
            if body.declaration.as_ref() == Some(&application.body)
                && !retained.contains(&body.id)
                && !checked_helpers.contains(&body.id)
                && !extra.contains(&body.id)
            {
                extra.push(body.id);
            }
        }
    }
    extra
}

/// Arm 16: Checks whether a `TerminalCallbackApplication` is covered by a
/// checked-provider (non-native) callback slot in `selected_plans` (either via
/// `PackagePolicyServiceMethod::calling` callback binders or a selected
/// `CheckedAdapter` provider row covering `boundary`).
pub(in crate::planning::package_review) fn checked_provider_callback_slot_covered(
    module: &TerminalModule,
    selected_plans: &[PackagePolicyProviderPlan],
    provided_boundaries: &[BoundaryMachineId],
    application: &TerminalCallbackApplication,
    boundary: BoundaryMachineId,
) -> bool {
    if !application.entry_admitted || provided_boundaries.binary_search(&boundary).is_err() {
        return false;
    }
    let Some(header) = module.boundary_machine(boundary) else {
        return false;
    };
    let Some(boundary_name) = non_empty_identity(module, header.identity) else {
        return false;
    };
    let requirement_text = application.requirement.as_ref();
    if requirement_text.is_empty() {
        return false;
    }

    selected_plans.iter().any(|plan| {
        let method_calling_match = plan.methods.iter().any(|method| {
            method.calling().iter().any(|calling_plan| {
                calling_plan.callbacks.binders.iter().any(|binder| {
                    binder.static_machine_ordinal == application.static_machine_ordinal
                        && (calling_plan.requirement.path == requirement_text
                            || short_path(&calling_plan.requirement.path)
                                == short_path(requirement_text)
                            || calling_plan.requirement.path == boundary_name
                            || short_path(&calling_plan.requirement.path)
                                == short_path(boundary_name))
                })
            })
        });
        if method_calling_match {
            return true;
        }
        plan.rows.iter().any(|row| {
            matches!(
                row.binding,
                PackagePolicyProviderBinding::CheckedAdapter { .. }
            ) && (requirement_identity_matches(row, boundary_name)
                || requirement_identity_matches(row, requirement_text)
                || short_path(&row.requirement.path) == short_path(boundary_name))
        })
    })
}

/// Arm 17: Determines whether an unresolved `CallableInvocation` in `body` is
/// contractually bounded by a declared static callback parameter recorded in
/// `PackagePolicyServiceReachDependency::parameters` on its reviewed callable.
///
/// Genuinely unresolved `ComputedCall`s (including unbound runtime callable
/// parameters with no static callback parameter binder) return `false` and
/// remain strictly fail-closed.
pub(in crate::planning::package_review) fn is_contractual_deferred_callback_call(
    module: &TerminalModule,
    package: PackageKeyIdentity,
    body: &terminal_psi::TerminalMachine,
    static_reach_binding: Option<u32>,
    selected_machines: &[MachineId],
    callables: &[PackagePolicyCallable],
    is_reviewed_machine: &impl Fn(MachineId) -> bool,
) -> bool {
    if selected_machines
        .iter()
        .any(|&target| !is_reviewed_machine(target))
    {
        return false;
    }
    let Some(decl) = body.declaration.as_ref() else {
        return false;
    };
    let Some(raw_name) = non_empty_identity(module, decl.machine.identity()) else {
        return false;
    };
    let expected =
        parse_exact_nominal_identity(raw_name).unwrap_or_else(|| PackageReviewNominalIdentity {
            owner: PackageReviewNominalOwner::Package(package),
            path: raw_name.to_owned(),
        });
    let Some(callable) = callables.iter().find(|candidate| {
        candidate.identity == expected
            || (candidate.identity.owner == expected.owner
                && short_path(&candidate.identity.path) == short_path(&expected.path))
    }) else {
        return false;
    };
    if callable.service_reach_dependency.parameters.is_empty() {
        return false;
    }
    if let Some(bound_ordinal) = static_reach_binding
        && !callable
            .service_reach_dependency
            .parameters
            .contains(&bound_ordinal)
    {
        return false;
    }
    callable
        .service_reach_dependency
        .parameters
        .iter()
        .all(|&ordinal| {
            matches!(
                callable
                    .type_parameters
                    .get(ordinal as usize)
                    .map(|parameter| &parameter.kind),
                Some(PackagePolicyTypeParameterKind::Machine(
                    PackagePolicyMachineParameterContract::Nominal { .. }
                )) | Some(PackagePolicyTypeParameterKind::Machine(
                    PackagePolicyMachineParameterContract::Structural(_)
                ))
            )
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{BlockId, ContractId, EdgeId, OperationId, PackageKeyIdentity};
    use service_surface::identities::ProviderIdentityTable;
    use terminal_psi::{
        Block, BoundaryApplicationCandidate, BoundaryDeclarationRole, BoundaryMachineDeclaration,
        BoundaryMachineResult, CheckedMachineDeclaration, MachineContract,
        NominalDeclarationIdentity, Operation, OperationKind, OperationResult,
        ProviderInstanceRequirements, RegisterTargetApplicability,
        TerminalBoundaryApplicationDemand, TerminalIdentityTableBuilder, TerminalMachine,
        Terminator,
    };

    fn pkg(byte: u8) -> PackageKeyIdentity {
        PackageKeyIdentity::from_digest([byte; 32]).expect("non-zero package digest")
    }

    fn nominal(owner: PackageKeyIdentity, path: &str) -> PackageReviewNominalIdentity {
        PackageReviewNominalIdentity {
            owner: PackageReviewNominalOwner::Package(owner),
            path: path.to_owned(),
        }
    }

    fn checked_decl(id: TerminalIdentityIndex) -> CheckedMachineDeclaration {
        CheckedMachineDeclaration {
            crypto_round: None,
            machine: NominalDeclarationIdentity::new(id),
            state: NominalDeclarationIdentity::new(id),
            semantic_declaration: id,
            parameter_types: Vec::new(),
            callable: id,
            result_type: id,
            contract: [1u8; 32],
            published_may_suspend: false,
            published_may_block: false,
            specialization: None,
        }
    }

    fn test_machine(
        id: MachineId,
        decl_id: TerminalIdentityIndex,
        operations: Vec<Operation>,
    ) -> TerminalMachine {
        let block_id = BlockId::new(1).expect("block id");
        let mut block = Block::plain(
            block_id,
            Vec::new(),
            Terminator::ReturnUnit {
                edge: EdgeId::new(1).expect("edge id"),
                cleanup_actions: Default::default(),
            },
        );
        block.operations = operations.into();
        let mut contract = MachineContract::empty(ContractId::new(id.get()).expect("contract id"));
        contract.declaration = Some(checked_decl(decl_id));
        TerminalMachine {
            call_formations: Default::default(),
            assembly_target_requirement: RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            id,
            attachment: None,
            ranked_scc: None,
            structural_places: Default::default(),
            block_entry_claims: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: block_id,
            blocks: vec![block].into(),
            contract,
        }
    }

    fn sample_plan(
        owner: PackageKeyIdentity,
        target: TargetProfile,
        schema_path: &str,
        requirement_path: &str,
        realization_path: &str,
        provider_path: &str,
        schema_app: Option<&str>,
    ) -> PackagePolicyProviderPlan {
        let schema_decl = nominal(owner, schema_path);
        let req_decl = nominal(owner, requirement_path);
        let real_decl = nominal(owner, realization_path);
        let provider_decl = nominal(owner, provider_path);
        PackagePolicyProviderPlan {
            plan_name: format!("plan::{schema_path}::{provider_path}"),
            realizing_package: Some(owner),
            schema_declaration: schema_decl.clone(),
            schema_application: schema_app.map(|canonical| PackageReviewTypeIdentity {
                canonical: canonical.to_owned(),
            }),
            provider_type: provider_path.to_owned(),
            provider_type_declaration: Some(provider_decl),
            provider_application: None,
            target: target.target_name().to_owned(),
            methods: vec![PackagePolicyServiceMethod {
                completion: semantic_vocabulary::BoundaryCompletion::NormalReturn,
                name: "apply".to_owned(),
                requirement_owner: schema_decl,
                requirement: req_decl.clone(),
                signature: PackagePolicyServiceSignature {
                    schema_arguments: Vec::new(),
                    schema_lifetime_parameter_count: 0,
                    schema_lifetime_arguments: Vec::new(),
                    application_lifetime_parameter_count: 0,
                    requirement_arguments: Vec::new(),
                    requirement_lifetime_arguments: Vec::new(),
                    requirement_lifetime_parameter_count: 0,
                    static_parameters: Vec::new(),
                    parameters: Vec::new(),
                    result: None,
                },
                authority: PackagePolicyServiceAuthority {
                    service_reach: Vec::new(),
                    synchronous_invocations: Vec::new(),
                    progress_premises: Vec::new(),
                },
                parameter_count: 0,
                parameter_type_identities: Vec::new(),
                entry_claims: Vec::new(),
                has_result: false,
                result_type_identity: None,
                domain_memberships: Vec::new(),
                result_claims: Vec::new(),
                service_reach: Vec::new(),
                synchronous_invocations: Vec::new(),
                may_suspend: false,
                may_block: false,
                admitted_same_stack_bytes: 0,
                terminates_guarantee: false,
                termination_premises: Vec::new(),
                identities: ProviderIdentityTable::default(),
                calling: Vec::new(),
            }],
            rows: vec![PackagePolicyProviderRow {
                method: "apply".to_owned(),
                requirement: req_decl,
                requirement_application: schema_app.map(str::to_owned),
                realization: Some(real_decl),
                native_build: None,
                requirement_lifetime_partition: Vec::new(),
                admitted_same_stack_bytes: 0,
                binding: PackagePolicyProviderBinding::CheckedAdapter {
                    machine_identity: realization_path.to_owned(),
                    machine_package_identity: Some(owner),
                },
                compiler_intrinsic_execution: None,
                installation_reach: None,
            }],
            grants: Vec::new(),
        }
    }

    fn base_policy(
        owner: PackageKeyIdentity,
        target: TargetProfile,
        plans: Vec<PackagePolicyProviderPlan>,
        callables: Vec<PackagePolicyCallable>,
        operators: Vec<PackagePolicyOperatorShape>,
    ) -> PackagePolicyBaseline {
        PackagePolicyBaseline {
            schema_version: review_evidence::encoding::PACKAGE_POLICY_BASELINE_VERSION,
            package: owner,
            target,
            public_api: PackagePolicyPublicApi {
                traits: Vec::new(),
                conformances: Vec::new(),
                domains: Vec::new(),
                propositions: Vec::new(),
                mathematical_definitions: Vec::new(),
                consts: Vec::new(),
                operators,
                data: Vec::new(),
                type_aliases: Vec::new(),
            },
            callables: PackagePolicyCallables {
                package: owner,
                target,
                callables,
            },
            selected_providers: PackagePolicySelectedProviders {
                package: owner,
                target,
                plans,
                families: Vec::new(),
                boundary_grants: Vec::new(),
                exports: Vec::new(),
            },
            terminal_permissions: PackagePolicyTerminalPermissions {
                package: owner,
                target,
                services: Vec::new(),
            },
            representation: PackagePolicyRepresentation {
                package: owner,
                target: PackageReviewRepresentationTarget {
                    profile: PackageReviewRepresentationTargetProfile::LinuxX64,
                    architecture: PackageReviewRepresentationArchitecture::X86_64,
                    object_format: PackageReviewRepresentationObjectFormat::Elf,
                    pointer_size: 8,
                    pointer_alignment: 8,
                },
                declarations: Vec::new(),
                producer_availability: Vec::new(),
                selected_availability: Vec::new(),
                demands: Vec::new(),
            },
            native_bindings: Vec::new(),
            external_supplies: Vec::new(),
            dangerous_capabilities: Vec::new(),
            slack_uses: Vec::new(),
            semantic_dependencies: Vec::new(),
            boundary_applications: PackagePolicyBoundaryApplications {
                demands: Vec::new(),
                realizations: Vec::new(),
            },
            service_audits: Vec::new(),
            restricted_build_requests: Vec::new(),
            component_assumptions: Vec::new(),
        }
    }

    #[test]
    fn arm12_provider_instance_requirements_positive_and_negative_twins() {
        let owner = pkg(1);
        let target = TargetProfile::LinuxX64;
        let mut ids = TerminalIdentityTableBuilder::default();
        let req_id = ids.intern("main.omg::Store::apply");
        let decl_app =
            ids.intern("trait-application(name(main.omg::Store),args(named(name(u32))))");
        let cand_id = ids.intern("main.omg::MemStore::apply");
        let mut module = TerminalModule::declarations();
        module.identities = ids.build();
        module
            .interfaces
            .provider_instance_requirements
            .push(ProviderInstanceRequirements {
                template: req_id,
                package: Some(owner),
                selecting_declaration: None,
                source_candidate_identity: cand_id,
                required_instances: vec![RequiredProviderInstance {
                    requirement_identity: req_id,
                    candidate_identity: cand_id,
                    declaration_application: decl_app,
                    receiving_application: decl_app,
                    receiving_region_arguments: Vec::new(),
                }],
            });

        // Negative twin: missing matching admitted applied provider row -> refused.
        assert!(verify_provider_instance_requirements(&module, &[]).is_err());

        // Positive twin: matching admitted applied provider row -> accepted.
        let plan = sample_plan(
            owner,
            target,
            "main.omg::Store",
            "main.omg::Store::apply",
            "main.omg::MemStore::apply",
            "main.omg::MemStore",
            Some("trait-application(name(main.omg::Store),args(named(name(u32))))"),
        );
        assert!(verify_provider_instance_requirements(&module, &[plan]).is_ok());
    }

    #[test]
    fn arm13_and_arm14_boundary_applications_and_families_validate_v82() {
        let owner = pkg(2);
        let target = TargetProfile::LinuxX64;
        let coord = PackageReviewOperatorCoordinate {
            identity: nominal(owner, "main.omg::AddOp"),
            parameter_dispatch: "named(name(u32))".to_owned(),
            result_dispatch: String::new(),
        };
        let policy_req = coord.policy_requirement_identity();

        let mut ids = TerminalIdentityTableBuilder::default();
        let op_decl_id = ids.intern("main.omg::AddOp");
        let real_body_id = ids.intern("main.omg::U32Add::apply");
        let sel_id = ids.intern("main.omg::U32Add");
        let binder_id = ids.intern("type-binder(0)");
        let prod_id = ids.intern("main.omg::generic_add");

        let mut module = TerminalModule::declarations();
        module.identities = ids.build();

        // Add a machine owning operation 1 so Arm 14 can locate the producer.
        let op_id = OperationId::new(1).expect("non-zero op id");
        module.machines.push(test_machine(
            MachineId::new(1).expect("non-zero machine id"),
            prod_id,
            vec![Operation::unsuspended(
                op_id,
                OperationResult::Unit,
                OperationKind::CpuSupports {
                    feature: language_core::cpu_features::CpuFeature::X86_64(
                        language_core::cpu_features::X86TargetFeature::Avx2,
                    ),
                },
            )],
        ));

        let req = BoundaryOperatorRequirement::new(
            NominalDeclarationIdentity::new(op_decl_id),
            "named(name(u32))".into(),
            Some(owner),
        )
        .expect("valid requirement");

        module
            .interfaces
            .boundary_application_candidates
            .push(BoundaryApplicationCandidate {
                requirement: req.clone(),
                application: BoundaryApplication::Empty,
                selection_identity: sel_id,
                selection_package: Some(owner),
                target: Some(target.target_name().into()),
                body: checked_decl(real_body_id),
            });
        module.interfaces.boundary_application_demands.push(
            TerminalBoundaryApplicationDemand::new(
                op_id,
                req,
                BoundaryApplication::exact(vec![BoundaryApplicationArgument::type_argument(
                    0,
                    terminal_psi::BoundaryTypeIdentity::new(binder_id),
                )])
                .expect("ordered symbolic application"),
            ),
        );

        let plan = sample_plan(
            owner,
            target,
            "main.omg::AddOp",
            &policy_req.path,
            "main.omg::U32Add::apply",
            "main.omg::U32Add",
            None,
        );
        let producer_callable = PackagePolicyCallable {
            identity: nominal(owner, "main.omg::generic_add"),
            role: PackagePolicyCallableRole::Public,
            target_context: PackagePolicyTargetContext::TargetIndependent,
            supply: PackageReviewCallableSupply::CheckedBody,
            spelling: None,
            lifetime_parameter_count: 0,
            type_parameters: vec![PackagePolicyTypeParameter {
                kind: PackagePolicyTypeParameterKind::Type,
                bounds: PackageReviewDataProperties {
                    multiplicity: language_core::Multiplicity::Unrestricted,
                },
            }],
            conformance_bounds: Vec::new(),
            parameters: Vec::new(),
            native_callback_parameters: Vec::new(),
            return_type: None,
            conformances: Vec::new(),
            operator_realizations: Vec::new(),
            requirement_realizations: Vec::new(),
            contracts: Vec::new(),
            declared_service_reach: PackagePolicyServiceReach::Declared(Vec::new()),
            service_reach_dependency: PackagePolicyServiceReachDependency::default(),
            checked_service_reach: PackageReviewCheckedServiceReach::CheckedBody {
                realized: Vec::new(),
                concrete: Vec::new(),
            },
            unresolved_installation_reaches: Vec::new(),
            declared_synchronous_invocations: Some(Vec::new()),
            realized_synchronous_invocations: Vec::new(),
            capability_flows: Vec::new(),
            reachable_capability_flows: Vec::new(),
            checked_may_suspend: false,
            checked_may_block: false,
            declared_may_suspend: Some(false),
            declared_may_block: Some(false),
            declared_termination: Some(PackagePolicyTermination::NoGuarantee),
            checked_termination: PackagePolicyTermination::NoGuarantee,
            checked_crash: PackagePolicyCrash {
                interface: PackageReviewCrashInterface::PublishedCeiling,
                published: Vec::new(),
                structural_runtime_requirements: None,
                inferred: PackagePolicyInferredCrash::Complete { causes: Vec::new() },
            },
            mutation: PackagePolicyMutation {
                completeness: PackageReviewWriteFrameCompleteness::Complete,
                paths: Vec::new(),
            },
        };
        let public_operator = PackagePolicyOperatorShape {
            coordinate: coord.clone(),
            is_boundary: true,
            spelling: None,
            lifetime_parameter_count: 0,
            type_parameters: vec![PackagePolicyTypeParameter {
                kind: PackagePolicyTypeParameterKind::Type,
                bounds: PackageReviewDataProperties {
                    multiplicity: language_core::Multiplicity::Unrestricted,
                },
            }],
            parameters: Vec::new(),
            return_type: None,
            contracts: Vec::new(),
            published_crash: Vec::new(),
        };

        // Negative twin: symbolic demand missing its `public_api.operators` entry -> refused.
        assert!(
            project_boundary_applications(
                &module,
                owner,
                target,
                std::slice::from_ref(&plan),
                std::slice::from_ref(&producer_callable),
                &[],
                &[],
            )
            .is_err()
        );

        // Positive twin: projects cleanly into canonical v82 baseline passing `validate_canonical_structure()`.
        let projected = project_boundary_applications(
            &module,
            owner,
            target,
            std::slice::from_ref(&plan),
            std::slice::from_ref(&producer_callable),
            std::slice::from_ref(&public_operator),
            &[],
        )
        .expect("projection should succeed");
        assert_eq!(projected.realizations.len(), 1);
        assert_eq!(projected.families.len(), 1);
        assert_eq!(projected.demands.len(), 1);

        let mut baseline = base_policy(
            owner,
            target,
            vec![plan],
            vec![producer_callable],
            vec![public_operator],
        );
        baseline.selected_providers.families = projected.families;
        baseline.boundary_applications.demands = projected.demands;
        baseline.boundary_applications.realizations = projected.realizations;
        baseline
            .validate_canonical_structure()
            .expect("projected v82 baseline must satisfy validate_canonical_structure");
    }

    #[test]
    fn arm16_checked_provider_callback_slot_positive_and_negative_twins() {
        let owner = pkg(3);
        let target = TargetProfile::LinuxX64;
        let mut ids = TerminalIdentityTableBuilder::default();
        let boundary_name = ids.intern("main.omg::Runner::run");
        let owner_name = ids.intern("main.omg::Runner");
        let mut module = TerminalModule::declarations();
        module.identities = ids.build();
        let boundary_id = BoundaryMachineId::new(1).expect("boundary id");
        module
            .interfaces
            .boundary_machines
            .push(BoundaryMachineDeclaration {
                id: boundary_id,
                declaration: None,
                numeric_intrinsic: None,
                role: BoundaryDeclarationRole::Callable,
                kind: semantic_vocabulary::BoundaryRequirementKind::Operator,
                completion: semantic_vocabulary::BoundaryCompletion::NormalReturn,
                unconditional_termination: false,
                identity: boundary_name,
                owner: NominalDeclarationIdentity::new(owner_name),
                attachment: None,
                parameter_order: Vec::new(),
                scalar_parameters: Vec::new(),
                scalar_secret_parameters: Vec::new(),
                crash_routes: Vec::new(),
                structural_parameters: Vec::new(),
                result: BoundaryMachineResult::Unit,
                result_lifetimes: None,
                requires: Vec::new(),
                normal_qualifications: Vec::new(),
                scalar_domain_requirements: Vec::new(),
                membership_requires: Vec::new(),
                membership_ensures: Vec::new(),
                scalar_requires: Vec::new(),
                scalar_ensures: Vec::new(),
                reference_outputs: Vec::new(),
                program_local_root_introductions: Vec::new(),
                content_guarantees: Vec::new(),
                fixed_service_reach: Vec::new(),
                service_reach_is_installation_bound: false,
                owning_service: None,
                published_service_ceiling: Vec::new(),
                published_synchronous_entries: Vec::new(),
            });
        let application = TerminalCallbackApplication {
            application_index: 0,
            registrar_machine: MachineId::new(1).expect("machine id"),
            registrar: OperationId::new(1).expect("op id"),
            static_machine_ordinal: 0,
            requirement: "main.omg::Runner::run".into(),
            calling_owner_application: "main.omg::Runner".into(),
            boundary: Some(boundary_id),
            published_contract: [2u8; 32],
            entry_admitted: true,
            body: checked_decl(boundary_name),
        };
        let plan = sample_plan(
            owner,
            target,
            "main.omg::Runner",
            "main.omg::Runner::run",
            "main.omg::CheckedRunner::run",
            "main.omg::CheckedRunner",
            None,
        );

        // Positive twin: admitted callback on a checked-adapter boundary is covered.
        assert!(checked_provider_callback_slot_covered(
            &module,
            std::slice::from_ref(&plan),
            &[boundary_id],
            &application,
            boundary_id,
        ));

        // Negative twin: unadmitted callback or unprovided boundary fails closed.
        let mut unadmitted = application.clone();
        unadmitted.entry_admitted = false;
        assert!(!checked_provider_callback_slot_covered(
            &module,
            std::slice::from_ref(&plan),
            &[boundary_id],
            &unadmitted,
            boundary_id,
        ));
        assert!(!checked_provider_callback_slot_covered(
            &module,
            &[],
            &[boundary_id],
            &application,
            boundary_id,
        ));
    }

    #[test]
    fn arm17_contractual_deferred_callback_vs_unresolved_computed_call() {
        let owner = pkg(4);
        let mut ids = TerminalIdentityTableBuilder::default();
        let fn_name = ids.intern("main.omg::apply_cb");
        let mut module = TerminalModule::declarations();
        module.identities = ids.build();
        let body = test_machine(MachineId::new(1).expect("machine id"), fn_name, Vec::new());

        let mut callable = PackagePolicyCallable {
            identity: nominal(owner, "main.omg::apply_cb"),
            role: PackagePolicyCallableRole::Public,
            target_context: PackagePolicyTargetContext::TargetIndependent,
            supply: PackageReviewCallableSupply::CheckedBody,
            spelling: None,
            lifetime_parameter_count: 0,
            type_parameters: Vec::new(),
            conformance_bounds: Vec::new(),
            parameters: Vec::new(),
            native_callback_parameters: Vec::new(),
            return_type: None,
            conformances: Vec::new(),
            operator_realizations: Vec::new(),
            requirement_realizations: Vec::new(),
            contracts: Vec::new(),
            declared_service_reach: PackagePolicyServiceReach::Declared(Vec::new()),
            service_reach_dependency: PackagePolicyServiceReachDependency::default(),
            checked_service_reach: PackageReviewCheckedServiceReach::CheckedBody {
                realized: Vec::new(),
                concrete: Vec::new(),
            },
            unresolved_installation_reaches: Vec::new(),
            declared_synchronous_invocations: Some(Vec::new()),
            realized_synchronous_invocations: Vec::new(),
            capability_flows: Vec::new(),
            reachable_capability_flows: Vec::new(),
            checked_may_suspend: false,
            checked_may_block: false,
            declared_may_suspend: Some(false),
            declared_may_block: Some(false),
            declared_termination: Some(PackagePolicyTermination::NoGuarantee),
            checked_termination: PackagePolicyTermination::NoGuarantee,
            checked_crash: PackagePolicyCrash {
                interface: PackageReviewCrashInterface::PublishedCeiling,
                published: Vec::new(),
                structural_runtime_requirements: None,
                inferred: PackagePolicyInferredCrash::Complete { causes: Vec::new() },
            },
            mutation: PackagePolicyMutation {
                completeness: PackageReviewWriteFrameCompleteness::Complete,
                paths: Vec::new(),
            },
        };

        // Negative twin: runtime callable with no static callback parameter binder -> refused.
        assert!(!is_contractual_deferred_callback_call(
            &module,
            owner,
            &body,
            None,
            &[],
            std::slice::from_ref(&callable),
            &|_| true,
        ));

        // Positive twin: declared static callback parameter recorded in `service_reach_dependency.parameters`.
        callable.type_parameters.push(PackagePolicyTypeParameter {
            kind: PackagePolicyTypeParameterKind::Machine(
                PackagePolicyMachineParameterContract::Structural(
                    PackagePolicyMachineParameterSignature {
                        lifetime_parameter_count: 0,
                        type_parameters: Vec::new(),
                        conformance_bounds: Vec::new(),
                        parameters: Vec::new(),
                        return_type: None,
                        contracts: Vec::new(),
                        published_crash: None,
                        service_reach: None,
                        service_reach_is_installation_bound: false,
                        synchronous_invocations: Vec::new(),
                        suspends: false,
                        blocks: false,
                        termination: PackagePolicyTermination::NoGuarantee,
                    },
                ),
            ),
            bounds: PackageReviewDataProperties {
                multiplicity: language_core::Multiplicity::Unrestricted,
            },
        });
        callable.service_reach_dependency.parameters.push(0);
        assert!(is_contractual_deferred_callback_call(
            &module,
            owner,
            &body,
            Some(0),
            &[],
            std::slice::from_ref(&callable),
            &|_| true,
        ));
        // Negative twin: static_reach_binding pointing to undeclared binder ordinal -> refused.
        assert!(!is_contractual_deferred_callback_call(
            &module,
            owner,
            &body,
            Some(1),
            &[],
            std::slice::from_ref(&callable),
            &|_| true,
        ));
    }
}
