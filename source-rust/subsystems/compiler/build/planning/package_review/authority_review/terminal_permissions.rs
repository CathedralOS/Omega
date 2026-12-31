// Discovers pass-1 `SemanticBindingReviewCandidate` proposals and projects
// pass-2 `AcceptedSemanticBinding` inputs into canonical v82
// `PackagePolicyTerminalPermissions` rows.
//
// Pass 1 (`discover_semantic_binding_candidates`) inspects checked
// `TerminalModule::interfaces::service_schemas` and selected `ProviderPlan`s to
// propose at most one candidate per `AcceptedSemanticBindingRole`:
//   - Plan-bound roles (`ConsoleIo`, `ProcessExitExitProcessI32`) bind their
//     selected provider plan digest and propose their terminal-authority
//     permission rows.
//   - Host-service roles (`FilesystemHostService`, `TimeHostService`) bind the
//     checked service schema without a provider plan digest; root permission
//     rows are settled by `package-manager` from the candidate's `ServiceSchema`.
//
// Pass 2 (`project_terminal_permissions`) validates every
// `AcceptedSemanticBinding` fail-closed against the checked target module's
// service schemas and selected provider plans, rejecting schema/plan digest
// mismatches, unknown/unmatched services, duplicate roles, duplicate/conflicting
// services, or detached permission rows, and projects every non-empty permission
// set into a canonically sorted `Vec<PackagePolicyTerminalService>`.

use super::super::{declarations::unavailable, services::ReviewedService};
use build_providers::{
    acceptance::{
        AcceptedSemanticBinding, AcceptedSemanticBindingRole, ServiceTerminalAuthorityPermission,
    },
    plans::{ProviderPlan, ServiceMethod, ServiceSchema},
};
use diagnostics::Diagnostic;
use provider_admission::{filesystem_host_permission_rows, time_host_permission_rows};
use review_evidence::record::{
    PackagePolicyServiceAuthority, PackagePolicyServiceMethod, PackagePolicyServiceSignature,
    PackagePolicyTerminalPermission, PackagePolicyTerminalService, PackageReviewNominalIdentity,
    PackageReviewNominalOwner, PackageReviewServiceIdentity, PackageReviewSignatureParameter,
    PackageReviewSynchronousInvocation, PackageReviewToolchainSourceIdentity,
    PackageReviewTypeIdentity, SemanticBindingReviewCandidate,
};
use semantic_vocabulary::{
    PackageKeyIdentity, TerminalAuthorityClass, TerminalAuthorityDisposition,
};
use service_surface::ServiceSynchronousInvocation;
use target::TargetProfile;
use terminal_psi::{TerminalModule, TerminalServiceSchema};

const PROCESS_EXIT_TRAIT_NAME: &str = "ProcessExit";
const PROCESS_EXIT_METHOD_NAME: &str = "exit_process";
const STANDARD_INPUT_SHORT_NAME: &str = "StandardInput";
const STANDARD_OUTPUT_SHORT_NAME: &str = "StandardOutput";

fn short_name(path: &str) -> &str {
    let trimmed = path.split('<').next().unwrap_or(path);
    trimmed.rsplit("::").next().unwrap_or(trimmed)
}

fn decode_hex_digest(hex: &str) -> Option<[u8; 32]> {
    if hex.len() != 64 {
        return None;
    }
    let mut digest = [0u8; 32];
    let (pairs, remainder) = hex.as_bytes().as_chunks::<2>();
    if !remainder.is_empty() {
        return None;
    }
    for (slot, chunk) in digest.iter_mut().zip(pairs) {
        let text = std::str::from_utf8(chunk).ok()?;
        *slot = u8::from_str_radix(text, 16).ok()?;
    }
    Some(digest)
}

fn parse_exact_nominal_identity(raw: &str) -> Option<PackageReviewNominalIdentity> {
    if let Some(rest) = raw.strip_prefix("nominal(package-owner(32:")
        && let Some((hex, tail)) = rest.split_once("),path(")
        && let Some(path) = tail.strip_suffix("))")
        && !path.is_empty()
    {
        let digest = decode_hex_digest(hex)?;
        let owner_pkg = PackageKeyIdentity::from_digest(digest)?;
        return Some(PackageReviewNominalIdentity {
            owner: PackageReviewNominalOwner::Package(owner_pkg),
            path: path.to_owned(),
        });
    }
    if let Some(rest) = raw.strip_prefix("nominal(toolchain-source-owner(32:")
        && let Some((hex, tail)) = rest.split_once("),path(")
        && let Some(path) = tail.strip_suffix("))")
        && !path.is_empty()
    {
        let digest = decode_hex_digest(hex)?;
        return Some(PackageReviewNominalIdentity {
            owner: PackageReviewNominalOwner::ToolchainSource(
                PackageReviewToolchainSourceIdentity { digest },
            ),
            path: path.to_owned(),
        });
    }
    None
}

fn is_filesystem_host_trait_name(name: &str) -> bool {
    matches!(
        short_name(name),
        "FilesystemHost"
            | "FilesystemHostService"
            | "PosixFilesystemHost"
            | "WindowsFilesystemHost"
    )
}

fn is_time_host_trait_name(name: &str) -> bool {
    matches!(short_name(name), "TimeHost" | "TimeHostService")
}

fn is_console_io_trait_name(name: &str) -> bool {
    short_name(name).ends_with("ConsoleIo")
}

fn is_process_exit_trait_name(name: &str) -> bool {
    short_name(name) == PROCESS_EXIT_TRAIT_NAME
}

fn resolve_service_identity_for_terminal_schema(
    module: &TerminalModule,
    schema: &TerminalServiceSchema,
    reviewed_services: &[ReviewedService],
) -> Option<PackageReviewServiceIdentity> {
    let application_text = module.identities.text(schema.application);
    if let Some(app_text) = application_text
        && let Some(reviewed) = module
            .interfaces
            .services
            .iter()
            .find(|service| module.identities.text(service.identity) == Some(app_text))
            .and_then(|service| {
                reviewed_services
                    .iter()
                    .find(|reviewed| reviewed.id == service.id)
            })
    {
        return Some(reviewed.identity.clone());
    }
    if let Some(decl_text) = module.identities.text(schema.declaration)
        && let Some(nominal) = parse_exact_nominal_identity(decl_text)
    {
        let matched = reviewed_services
            .iter()
            .find(|reviewed| reviewed.identity.declaration == nominal);
        if let Some(reviewed) = matched {
            return Some(reviewed.identity.clone());
        }
        return Some(PackageReviewServiceIdentity {
            declaration: nominal,
            application: None,
        });
    }
    let trait_name = schema.surface.identity_text(schema.surface.trait_name);
    let mut matches = reviewed_services.iter().filter(|reviewed| {
        let path_matches = reviewed.identity.declaration.path == trait_name
            || short_name(&reviewed.identity.declaration.path) == short_name(trait_name);
        let owner_matches = match schema.surface.trait_package_identity {
            Some(owner_pkg) => {
                reviewed.identity.declaration.owner == PackageReviewNominalOwner::Package(owner_pkg)
            }
            None => matches!(
                reviewed.identity.declaration.owner,
                PackageReviewNominalOwner::ToolchainSource(_)
            ),
        };
        path_matches && owner_matches
    });
    match (matches.next(), matches.next()) {
        (Some(reviewed), None) => Some(reviewed.identity.clone()),
        _ => None,
    }
}

fn resolve_service_identity_for_plan(
    module: &TerminalModule,
    plan: &ProviderPlan,
    reviewed_services: &[ReviewedService],
) -> Option<PackageReviewServiceIdentity> {
    let plan_schema_digest =
        ServiceSchema::from_declaration(plan.schema.declaration.clone()).identity_digest();
    let mut schema_matches = module.interfaces.service_schemas.iter().filter(|schema| {
        ServiceSchema::from_declaration(schema.surface.clone()).identity_digest()
            == plan_schema_digest
    });
    if let (Some(matched_schema), None) = (schema_matches.next(), schema_matches.next())
        && let Some(identity) =
            resolve_service_identity_for_terminal_schema(module, matched_schema, reviewed_services)
    {
        return Some(identity);
    }
    let trait_name = plan
        .schema
        .identity_text(plan.schema.declaration.trait_name);
    let mut matches = reviewed_services.iter().filter(|reviewed| {
        let path_matches = reviewed.identity.declaration.path == trait_name
            || short_name(&reviewed.identity.declaration.path) == short_name(trait_name);
        let owner_matches = match plan.schema.declaration.trait_package_identity {
            Some(owner_pkg) => {
                reviewed.identity.declaration.owner == PackageReviewNominalOwner::Package(owner_pkg)
            }
            None => matches!(
                reviewed.identity.declaration.owner,
                PackageReviewNominalOwner::ToolchainSource(_)
            ),
        };
        path_matches && owner_matches
    });
    match (matches.next(), matches.next()) {
        (Some(reviewed), None) => Some(reviewed.identity.clone()),
        _ => None,
    }
}

fn console_io_permission_rows(
    schema: &ServiceSchema,
) -> Option<(
    Vec<ServiceTerminalAuthorityPermission>,
    terminal_psi::TerminalIdentityTable,
)> {
    let digest = schema.identity_digest();
    let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
    let mut rows = Vec::with_capacity(schema.declaration.methods.len());
    for method in &schema.declaration.methods {
        let mut classes = Vec::new();
        for reached in &method.service_reach {
            match short_name(reached) {
                STANDARD_INPUT_SHORT_NAME
                    if !classes.contains(&TerminalAuthorityClass::ProcessInput) =>
                {
                    classes.push(TerminalAuthorityClass::ProcessInput);
                }
                STANDARD_OUTPUT_SHORT_NAME
                    if !classes.contains(&TerminalAuthorityClass::ProcessOutput) =>
                {
                    classes.push(TerminalAuthorityClass::ProcessOutput);
                }
                _ => {}
            }
        }
        let requirement_text = schema.identity_text(method.requirement_identity);
        if requirement_text.is_empty() {
            return None;
        }
        rows.push(ServiceTerminalAuthorityPermission::new(
            digest,
            identities.intern(requirement_text),
            TerminalAuthorityDisposition::from_classes(classes),
        ));
    }
    if rows.is_empty() {
        return None;
    }
    Some((rows, identities.build()))
}

fn process_exit_permission_rows(
    schema: &ServiceSchema,
) -> Option<(
    Vec<ServiceTerminalAuthorityPermission>,
    terminal_psi::TerminalIdentityTable,
)> {
    let digest = schema.identity_digest();
    let method = schema
        .declaration
        .methods
        .iter()
        .find(|candidate| candidate.name.as_ref() == PROCESS_EXIT_METHOD_NAME)?;
    let requirement_text = schema.identity_text(method.requirement_identity);
    if requirement_text.is_empty() {
        return None;
    }
    let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
    let permission = ServiceTerminalAuthorityPermission::new(
        digest,
        identities.intern(requirement_text),
        TerminalAuthorityDisposition::from_classes([TerminalAuthorityClass::ProcessTermination]),
    );
    Some((vec![permission], identities.build()))
}

/// Pass-1 discovery: inspects the checked module's service schemas and selected
/// provider plans to propose inert `SemanticBindingReviewCandidate` entries for
/// the four `AcceptedSemanticBindingRole`s.
pub(in crate::planning::package_review) fn discover_semantic_binding_candidates(
    module: &TerminalModule,
    plans: &[ProviderPlan],
    reviewed_services: &[ReviewedService],
    package: PackageKeyIdentity,
) -> Vec<SemanticBindingReviewCandidate> {
    let mut console_candidate: Option<Option<SemanticBindingReviewCandidate>> = None;
    let mut process_exit_candidate: Option<Option<SemanticBindingReviewCandidate>> = None;
    let mut filesystem_candidate: Option<Option<SemanticBindingReviewCandidate>> = None;
    let mut time_candidate: Option<Option<SemanticBindingReviewCandidate>> = None;

    let record_unique = |slot: &mut Option<Option<SemanticBindingReviewCandidate>>,
                         candidate: SemanticBindingReviewCandidate| {
        match slot {
            None => *slot = Some(Some(candidate)),
            Some(Some(existing)) if existing == &candidate => {}
            Some(_) => *slot = Some(None),
        }
    };

    for plan in plans {
        let trait_name = plan
            .schema
            .identity_text(plan.schema.declaration.trait_name);
        if plan.schema.declaration.trait_package_identity.is_none()
            && is_process_exit_trait_name(trait_name)
            && let Some((permissions, identities)) = process_exit_permission_rows(&plan.schema)
        {
            let declaration_path =
                resolve_service_identity_for_plan(module, plan, reviewed_services)
                    .map(|identity| identity.declaration.path)
                    .unwrap_or_else(|| trait_name.to_owned());
            let binding_package = plan
                .origin_package_identity
                .or(plan.provider_type_package_identity)
                .unwrap_or(package);
            if let Ok(binding) = AcceptedSemanticBinding::new(
                AcceptedSemanticBindingRole::ProcessExitExitProcessI32,
                binding_package,
                declaration_path,
                plan.schema_identity_digest(),
                plan.identity_digest(),
            ) && let Ok(binding) =
                binding.with_terminal_authority_permissions(permissions, &identities)
            {
                record_unique(
                    &mut process_exit_candidate,
                    SemanticBindingReviewCandidate::new(binding, plan.schema.clone()),
                );
            }
        } else if let Some(owner_pkg) = plan.schema.declaration.trait_package_identity
            && is_console_io_trait_name(trait_name)
            && let Some((permissions, identities)) = console_io_permission_rows(&plan.schema)
        {
            let declaration_path =
                resolve_service_identity_for_plan(module, plan, reviewed_services)
                    .map(|identity| identity.declaration.path)
                    .unwrap_or_else(|| trait_name.to_owned());
            if let Ok(binding) = AcceptedSemanticBinding::new(
                AcceptedSemanticBindingRole::ConsoleIo,
                owner_pkg,
                declaration_path,
                plan.schema_identity_digest(),
                plan.identity_digest(),
            ) && let Ok(binding) =
                binding.with_terminal_authority_permissions(permissions, &identities)
            {
                record_unique(
                    &mut console_candidate,
                    SemanticBindingReviewCandidate::new(binding, plan.schema.clone()),
                );
            }
        }
    }

    for terminal_schema in &module.interfaces.service_schemas {
        let Some(owner_pkg) = terminal_schema.surface.trait_package_identity else {
            continue;
        };
        if terminal_schema.surface.methods.is_empty() {
            continue;
        }
        let trait_name = terminal_schema
            .surface
            .identity_text(terminal_schema.surface.trait_name);
        let service_schema = ServiceSchema::from_declaration(terminal_schema.surface.clone());
        let declaration_path = resolve_service_identity_for_terminal_schema(
            module,
            terminal_schema,
            reviewed_services,
        )
        .map(|identity| identity.declaration.path)
        .unwrap_or_else(|| trait_name.to_owned());

        if is_filesystem_host_trait_name(trait_name) {
            let mut probe_identities = terminal_psi::TerminalIdentityTableBuilder::default();
            if filesystem_host_permission_rows(&service_schema, &mut probe_identities).is_ok()
                && let Ok(binding) = AcceptedSemanticBinding::new_service(
                    AcceptedSemanticBindingRole::FilesystemHostService,
                    owner_pkg,
                    declaration_path.clone(),
                    service_schema.identity_digest(),
                )
            {
                record_unique(
                    &mut filesystem_candidate,
                    SemanticBindingReviewCandidate::new(binding, service_schema.clone()),
                );
            }
        }
        if is_time_host_trait_name(trait_name) {
            let mut probe_identities = terminal_psi::TerminalIdentityTableBuilder::default();
            if time_host_permission_rows(&service_schema, &mut probe_identities).is_ok()
                && let Ok(binding) = AcceptedSemanticBinding::new_service(
                    AcceptedSemanticBindingRole::TimeHostService,
                    owner_pkg,
                    declaration_path,
                    service_schema.identity_digest(),
                )
            {
                record_unique(
                    &mut time_candidate,
                    SemanticBindingReviewCandidate::new(binding, service_schema),
                );
            }
        }
    }

    let mut candidates = Vec::new();
    for slot in [
        console_candidate,
        process_exit_candidate,
        filesystem_candidate,
        time_candidate,
    ] {
        if let Some(Some(candidate)) = slot {
            candidates.push(candidate);
        }
    }
    candidates.sort_by_key(|candidate| candidate.binding().role());
    candidates
}

fn declaration_path_matches(resolved_path: &str, expected_path: &str) -> bool {
    resolved_path == expected_path || short_name(resolved_path) == expected_path
}

fn find_reviewed_service_by_name<'a>(
    module: &TerminalModule,
    reviewed_services: &'a [ReviewedService],
    service_name: &str,
) -> Option<&'a ReviewedService> {
    module
        .interfaces
        .services
        .iter()
        .find(|service| module.identities.text(service.identity) == Some(service_name))
        .and_then(|service| {
            reviewed_services
                .iter()
                .find(|reviewed| reviewed.id == service.id)
        })
        .or_else(|| {
            let mut matches = reviewed_services.iter().filter(|reviewed| {
                reviewed.identity.declaration.path == service_name
                    || short_name(&reviewed.identity.declaration.path) == short_name(service_name)
            });
            match (matches.next(), matches.next()) {
                (Some(reviewed), None) => Some(reviewed),
                _ => None,
            }
        })
}

fn project_terminal_service_method(
    module: &TerminalModule,
    reviewed_services: &[ReviewedService],
    schema: &ServiceSchema,
    service_declaration: &PackageReviewNominalIdentity,
    surface_method: &ServiceMethod,
) -> Result<PackagePolicyServiceMethod, Vec<Diagnostic>> {
    let incomplete = || unavailable("the complete terminal-permission service method schema");
    if surface_method.name.is_empty() || !surface_method.termination_premises.is_empty() {
        return Err(incomplete());
    }
    let parameter_type_identities: Vec<String> = surface_method
        .parameter_type_identities
        .iter()
        .map(|&identity_id| schema.declaration.identities.text(identity_id).to_owned())
        .collect();
    if parameter_type_identities.len() != surface_method.parameter_count
        || parameter_type_identities.iter().any(String::is_empty)
    {
        return Err(incomplete());
    }
    let parameters: Vec<PackageReviewSignatureParameter> = parameter_type_identities
        .iter()
        .enumerate()
        .map(
            |(parameter_index, canonical)| PackageReviewSignatureParameter {
                name: format!("parameter_{parameter_index}"),
                type_identity: PackageReviewTypeIdentity {
                    canonical: canonical.clone(),
                },
                is_const: false,
                is_mutable: false,
            },
        )
        .collect();
    let result_type_identity = surface_method.has_result.then(|| {
        schema
            .declaration
            .identities
            .text(surface_method.result_type_identity)
            .to_owned()
    });
    if result_type_identity.as_ref().is_some_and(String::is_empty) {
        return Err(incomplete());
    }
    let result = result_type_identity
        .as_ref()
        .map(|canonical| PackageReviewTypeIdentity {
            canonical: canonical.clone(),
        });

    let requirement_owner = if surface_method.requirement_owner.is_empty()
        || surface_method.requirement_owner.as_ref()
            == schema.identity_text(schema.declaration.trait_name)
        || short_name(&surface_method.requirement_owner) == short_name(&service_declaration.path)
    {
        service_declaration.clone()
    } else if let Some(owner_pkg) = surface_method.requirement_owner_package_identity {
        PackageReviewNominalIdentity {
            owner: PackageReviewNominalOwner::Package(owner_pkg),
            path: surface_method.requirement_owner.to_string(),
        }
    } else {
        PackageReviewNominalIdentity {
            owner: service_declaration.owner,
            path: surface_method.requirement_owner.to_string(),
        }
    };
    let mut requirement = requirement_owner.clone();
    requirement.path.push_str("::");
    requirement.path.push_str(&surface_method.name);

    let mut authority_reach = Vec::with_capacity(surface_method.service_reach.len());
    for reached_name in &surface_method.service_reach {
        let reviewed = find_reviewed_service_by_name(module, reviewed_services, reached_name)
            .ok_or_else(incomplete)?;
        authority_reach.push(reviewed.identity.clone());
    }
    authority_reach.sort();
    authority_reach.dedup();

    let mut authority_synchronous_invocations =
        Vec::with_capacity(surface_method.synchronous_invocations.len());
    for invocation in &surface_method.synchronous_invocations {
        match invocation {
            ServiceSynchronousInvocation::Service(service_name) => {
                let reviewed =
                    find_reviewed_service_by_name(module, reviewed_services, service_name)
                        .ok_or_else(incomplete)?;
                authority_synchronous_invocations.push(
                    PackageReviewSynchronousInvocation::Service(reviewed.identity.clone()),
                );
            }
            ServiceSynchronousInvocation::Parameter(position) => {
                authority_synchronous_invocations
                    .push(PackageReviewSynchronousInvocation::Parameter(*position));
            }
            ServiceSynchronousInvocation::ProjectedParameter { parameter, path } => {
                authority_synchronous_invocations.push(
                    PackageReviewSynchronousInvocation::ProjectedParameter {
                        parameter: *parameter,
                        path: path.clone(),
                    },
                );
            }
        }
    }
    authority_synchronous_invocations.sort();
    authority_synchronous_invocations.dedup();

    Ok(PackagePolicyServiceMethod {
        completion: surface_method.completion,
        name: surface_method.name.to_string(),
        requirement_owner,
        requirement,
        signature: PackagePolicyServiceSignature {
            schema_arguments: Vec::new(),
            schema_lifetime_parameter_count: 0,
            schema_lifetime_arguments: Vec::new(),
            application_lifetime_parameter_count: 0,
            requirement_arguments: Vec::new(),
            requirement_lifetime_arguments: Vec::new(),
            requirement_lifetime_parameter_count: 0,
            static_parameters: Vec::new(),
            parameters,
            result,
        },
        authority: PackagePolicyServiceAuthority {
            service_reach: authority_reach,
            synchronous_invocations: authority_synchronous_invocations,
            progress_premises: Vec::new(),
        },
        parameter_count: surface_method.parameter_count,
        parameter_type_identities,
        entry_claims: surface_method.entry_claims.clone(),
        has_result: surface_method.has_result,
        result_type_identity,
        domain_memberships: surface_method.domain_memberships.clone(),
        result_claims: surface_method.result_claims.clone(),
        service_reach: surface_method
            .service_reach
            .iter()
            .map(ToString::to_string)
            .collect(),
        synchronous_invocations: surface_method.synchronous_invocations.clone(),
        may_suspend: surface_method.may_suspend,
        may_block: surface_method.may_block,
        admitted_same_stack_bytes: surface_method.admitted_same_stack_bytes,
        terminates_guarantee: surface_method.terminates_guarantee,
        termination_premises: surface_method.termination_premises.clone(),
        identities: schema.declaration.identities.clone(),
        calling: Vec::new(),
    })
}

fn match_binding_target(
    module: &TerminalModule,
    plans: &[ProviderPlan],
    reviewed_services: &[ReviewedService],
    binding: &AcceptedSemanticBinding,
) -> Result<(ServiceSchema, PackageReviewServiceIdentity), Vec<Diagnostic>> {
    match binding.role() {
        AcceptedSemanticBindingRole::ConsoleIo
        | AcceptedSemanticBindingRole::ProcessExitExitProcessI32 => {
            let expected_plan_digest =
                binding.selected_provider_plan_digest().ok_or_else(|| {
                    unavailable("the selected provider plan digest for a semantic binding")
                })?;
            let mut matching_plans = plans
                .iter()
                .filter(|plan| plan.identity_digest() == expected_plan_digest);
            let (Some(plan), None) = (matching_plans.next(), matching_plans.next()) else {
                return Err(unavailable(
                    "a unique selected provider plan matching the accepted semantic binding",
                ));
            };
            if plan.schema_identity_digest() != binding.normalized_schema_digest() {
                return Err(unavailable(
                    "an accepted semantic binding whose schema digest matches the selected provider plan",
                ));
            }
            let service_identity = resolve_service_identity_for_plan(
                module,
                plan,
                reviewed_services,
            )
            .ok_or_else(|| {
                unavailable("the checked service declaration for the accepted semantic binding")
            })?;
            if !declaration_path_matches(
                &service_identity.declaration.path,
                binding.declaration_path(),
            ) {
                return Err(unavailable(
                    "an accepted semantic binding matching the checked service declaration path",
                ));
            }
            match binding.role() {
                AcceptedSemanticBindingRole::ConsoleIo => {
                    if service_identity.declaration.owner
                        != PackageReviewNominalOwner::Package(binding.package())
                    {
                        return Err(unavailable(
                            "an accepted ConsoleIo binding owned by its declared package",
                        ));
                    }
                }
                AcceptedSemanticBindingRole::ProcessExitExitProcessI32 => {
                    if !matches!(
                        service_identity.declaration.owner,
                        PackageReviewNominalOwner::ToolchainSource(_)
                    ) || !is_process_exit_trait_name(&service_identity.declaration.path)
                    {
                        return Err(unavailable(
                            "an accepted ProcessExit binding targeting the canonical core ProcessExit service",
                        ));
                    }
                    if let Some(plan_owner) = plan
                        .origin_package_identity
                        .or(plan.provider_type_package_identity)
                        && plan_owner != binding.package()
                    {
                        return Err(unavailable(
                            "an accepted ProcessExit binding matching its realizing provider package",
                        ));
                    }
                }
                AcceptedSemanticBindingRole::FilesystemHostService
                | AcceptedSemanticBindingRole::TimeHostService => unreachable!(),
            }
            Ok((plan.schema.clone(), service_identity))
        }
        AcceptedSemanticBindingRole::FilesystemHostService
        | AcceptedSemanticBindingRole::TimeHostService => {
            if binding.selected_provider_plan_digest().is_some() {
                return Err(unavailable(
                    "a host-service semantic binding without a provider plan digest",
                ));
            }
            let mut matched: Option<(ServiceSchema, PackageReviewServiceIdentity)> = None;
            for terminal_schema in &module.interfaces.service_schemas {
                let candidate_schema =
                    ServiceSchema::from_declaration(terminal_schema.surface.clone());
                if candidate_schema.identity_digest() != binding.normalized_schema_digest() {
                    continue;
                }
                let service_identity = resolve_service_identity_for_terminal_schema(
                    module,
                    terminal_schema,
                    reviewed_services,
                )
                .ok_or_else(|| {
                    unavailable(
                        "the checked service declaration for the accepted host-service binding",
                    )
                })?;
                if matched.is_some() {
                    return Err(unavailable(
                        "a unique checked service schema matching the accepted host-service binding",
                    ));
                }
                matched = Some((candidate_schema, service_identity));
            }
            if matched.is_none() {
                for plan in plans {
                    if plan.schema_identity_digest() != binding.normalized_schema_digest() {
                        continue;
                    }
                    let service_identity = resolve_service_identity_for_plan(
                        module,
                        plan,
                        reviewed_services,
                    )
                    .ok_or_else(|| {
                        unavailable(
                            "the checked service declaration for the accepted host-service binding",
                        )
                    })?;
                    if matched.is_some() {
                        return Err(unavailable(
                            "a unique checked service schema matching the accepted host-service binding",
                        ));
                    }
                    matched = Some((plan.schema.clone(), service_identity));
                }
            }
            let (schema, service_identity) = matched.ok_or_else(|| {
                unavailable(
                    "a checked target service schema matching the accepted semantic binding digest",
                )
            })?;
            if service_identity.declaration.owner
                != PackageReviewNominalOwner::Package(binding.package())
                || !declaration_path_matches(
                    &service_identity.declaration.path,
                    binding.declaration_path(),
                )
            {
                return Err(unavailable(
                    "an accepted host-service binding matching its checked package and declaration path",
                ));
            }
            Ok((schema, service_identity))
        }
    }
}

/// Pass-2 bound projection: validates every `AcceptedSemanticBinding` against
/// the checked target module's schemas and selected provider plans, rejecting
/// mismatches, duplicates, or detached permissions fail-closed, and projects
/// non-empty permission sets into canonical v82 `PackagePolicyTerminalService`s.
pub(in crate::planning::package_review) fn project_terminal_permissions<'a>(
    module: &TerminalModule,
    plans: &[ProviderPlan],
    reviewed_services: &[ReviewedService],
    accepted_bindings: impl IntoIterator<Item = &'a AcceptedSemanticBinding>,
    target: TargetProfile,
) -> Result<Vec<PackagePolicyTerminalService>, Vec<Diagnostic>> {
    let bindings: Vec<&AcceptedSemanticBinding> = accepted_bindings.into_iter().collect();
    if bindings.is_empty() {
        return Ok(Vec::new());
    }
    let mut seen_roles: Vec<AcceptedSemanticBindingRole> = Vec::with_capacity(bindings.len());
    let mut seen_services: Vec<PackageReviewServiceIdentity> = Vec::with_capacity(bindings.len());
    let mut projected_services: Vec<PackagePolicyTerminalService> = Vec::new();

    for binding in bindings {
        if seen_roles.contains(&binding.role()) {
            return Err(unavailable(
                "unique accepted semantic bindings per semantic role",
            ));
        }
        seen_roles.push(binding.role());

        let (schema, service_identity) =
            match_binding_target(module, plans, reviewed_services, binding)?;
        if seen_services.contains(&service_identity) {
            return Err(unavailable(
                "non-conflicting accepted semantic bindings per checked service",
            ));
        }
        seen_services.push(service_identity.clone());

        if binding.terminal_authority_permissions().is_empty() {
            continue;
        }

        let mut methods = Vec::with_capacity(schema.declaration.methods.len());
        let mut requirement_keys = Vec::with_capacity(schema.declaration.methods.len());
        for surface_method in &schema.declaration.methods {
            let projected_method = project_terminal_service_method(
                module,
                reviewed_services,
                &schema,
                &service_identity.declaration,
                surface_method,
            )?;
            let schema_req_text = schema.identity_text(surface_method.requirement_identity);
            requirement_keys.push((schema_req_text, projected_method.requirement.clone()));
            methods.push(projected_method);
        }
        if methods.is_empty() {
            return Err(unavailable("non-empty terminal-permission service schema"));
        }

        let permission_identities = binding.terminal_authority_permission_identities();
        let mut permissions = Vec::with_capacity(binding.terminal_authority_permissions().len());
        for grant in binding.terminal_authority_permissions() {
            if grant.service_schema() != binding.normalized_schema_digest() {
                return Err(unavailable(
                    "terminal-authority permissions bound to their accepted service schema digest",
                ));
            }
            let grant_requirement_text = permission_identities
                .text(grant.requirement_identity())
                .filter(|text| !text.is_empty())
                .ok_or_else(|| {
                    unavailable(
                        "a valid requirement identity on every terminal-authority permission",
                    )
                })?;
            let matched_requirement = requirement_keys
                .iter()
                .find(|(schema_key, nominal)| {
                    *schema_key == grant_requirement_text
                        || nominal.path == grant_requirement_text
                })
                .map(|(_, nominal)| nominal.clone())
                .ok_or_else(|| {
                    unavailable(
                        "a declared service method matching every accepted terminal-authority permission",
                    )
                })?;
            permissions.push(PackagePolicyTerminalPermission {
                requirement: matched_requirement,
                permitted: grant.permitted().clone(),
            });
        }
        permissions.sort_by(|left, right| left.requirement.cmp(&right.requirement));
        if permissions
            .windows(2)
            .any(|pair| pair[0].requirement == pair[1].requirement)
        {
            return Err(unavailable(
                "unique terminal-authority permission rows per service requirement",
            ));
        }

        let _ = target;
        projected_services.push(PackagePolicyTerminalService {
            service: service_identity,
            static_parameters: Vec::new(),
            lifetime_parameter_count: 0,
            methods,
            permissions,
        });
    }

    projected_services.sort_by(|left, right| left.service.cmp(&right.service));
    Ok(projected_services)
}

#[cfg(test)]
mod tests {
    use super::*;
    use build_providers::plans::{ProviderPlanRow, ServiceSurface};
    use review_evidence::record::PackagePolicyTerminalPermissions;
    use semantic_vocabulary::{
        ServiceId,
        provider_identity::{ProviderPlanDigest, ServiceSchemaDigest},
    };
    use std::sync::Arc;

    fn sample_package(byte: u8) -> PackageKeyIdentity {
        PackageKeyIdentity::from_digest([byte; 32]).unwrap()
    }

    fn make_host_service_module(
        package: PackageKeyIdentity,
        trait_name: &str,
        method_names: &[&str],
    ) -> (TerminalModule, Vec<ReviewedService>, ServiceSchema) {
        let mut surface = ServiceSurface::default();
        surface.trait_package_identity = Some(package);
        surface.trait_name = surface.identities.intern(trait_name);
        let i32_ty = surface.identities.intern("i32");
        for &method_name in method_names {
            let req_text = format!("{trait_name}::{method_name}");
            surface.methods.push(ServiceMethod {
                name: method_name.into(),
                requirement_owner: trait_name.into(),
                requirement_owner_package_identity: Some(package),
                requirement_identity: surface.identities.intern(&req_text),
                parameter_count: 1,
                parameter_type_identities: vec![i32_ty],
                has_result: true,
                result_type_identity: i32_ty,
                ..Default::default()
            });
        }
        let surface = Arc::new(surface);
        let service_schema = ServiceSchema::from_declaration(Arc::clone(&surface));

        let mut module = TerminalModule::declarations();
        let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
        let decl_id = identities.intern(trait_name);
        let app_id = identities.intern(trait_name);
        module.identities = identities.build();
        module
            .interfaces
            .services
            .push(terminal_psi::ServiceDeclaration {
                id: ServiceId::new(1).unwrap(),
                identity: app_id,
                parents: Vec::new(),
            });
        module
            .interfaces
            .service_schemas
            .push(TerminalServiceSchema {
                declaration: decl_id,
                application: app_id,
                surface,
            });
        let reviewed = vec![ReviewedService {
            id: ServiceId::new(1).unwrap(),
            identity: PackageReviewServiceIdentity {
                declaration: PackageReviewNominalIdentity {
                    owner: PackageReviewNominalOwner::Package(package),
                    path: trait_name.to_owned(),
                },
                application: None,
            },
        }];
        (module, reviewed, service_schema)
    }

    fn make_console_plan_fixture(
        package: PackageKeyIdentity,
    ) -> (TerminalModule, Vec<ReviewedService>, ProviderPlan) {
        let mut surface = ServiceSurface::default();
        surface.trait_package_identity = Some(package);
        surface.trait_name = surface.identities.intern("WindowsConsoleIo");
        let i32_ty = surface.identities.intern("i32");
        let write_req = surface.identities.intern("WindowsConsoleIo::write");
        surface.methods.push(ServiceMethod {
            name: "write".into(),
            requirement_owner: "WindowsConsoleIo".into(),
            requirement_owner_package_identity: Some(package),
            requirement_identity: write_req,
            parameter_count: 1,
            parameter_type_identities: vec![i32_ty],
            has_result: true,
            result_type_identity: i32_ty,
            service_reach: vec!["StandardOutput".into()],
            ..Default::default()
        });
        let surface = Arc::new(surface);
        let schema = ServiceSchema::from_declaration(Arc::clone(&surface));

        let mut plan = ProviderPlan {
            name: "console_plan".into(),
            provider_type: "WindowsConsoleProvider".into(),
            provider_type_package_identity: Some(package),
            target: TargetProfile::WindowsX64.target_name().into(),
            schema,
            origin_package_identity: Some(package),
            origin_package: "console".into(),
            ..Default::default()
        };
        let plan_req = plan.identities.intern("WindowsConsoleIo::write");
        plan.rows.push(ProviderPlanRow {
            method: "write".into(),
            requirement_identity: plan_req,
            declared_requirement_identity: plan_req,
            calling_signature: None,
            requirement_lifetime_partition: Vec::new(),
            admitted_same_stack_bytes: 0,
            binding: build_providers::plans::ProviderBinding::CompilerIntrinsic {
                machine: "HostedWriteByteI32".into(),
            },
        });

        let mut module = TerminalModule::declarations();
        let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
        let decl_id = identities.intern("WindowsConsoleIo");
        let app_id = identities.intern("WindowsConsoleIo");
        let stdout_id = identities.intern("StandardOutput");
        module.identities = identities.build();
        module
            .interfaces
            .services
            .push(terminal_psi::ServiceDeclaration {
                id: ServiceId::new(1).unwrap(),
                identity: app_id,
                parents: Vec::new(),
            });
        module
            .interfaces
            .services
            .push(terminal_psi::ServiceDeclaration {
                id: ServiceId::new(2).unwrap(),
                identity: stdout_id,
                parents: Vec::new(),
            });
        module
            .interfaces
            .service_schemas
            .push(TerminalServiceSchema {
                declaration: decl_id,
                application: app_id,
                surface,
            });
        let reviewed = vec![
            ReviewedService {
                id: ServiceId::new(1).unwrap(),
                identity: PackageReviewServiceIdentity {
                    declaration: PackageReviewNominalIdentity {
                        owner: PackageReviewNominalOwner::Package(package),
                        path: "WindowsConsoleIo".to_owned(),
                    },
                    application: None,
                },
            },
            ReviewedService {
                id: ServiceId::new(2).unwrap(),
                identity: PackageReviewServiceIdentity {
                    declaration: PackageReviewNominalIdentity {
                        owner: PackageReviewNominalOwner::ToolchainSource(
                            PackageReviewToolchainSourceIdentity { digest: [9; 32] },
                        ),
                        path: "StandardOutput".to_owned(),
                    },
                    application: None,
                },
            },
        ];
        (module, reviewed, plan)
    }

    #[test]
    fn pass1_discovers_host_service_and_console_candidates_and_pass2_projects_canonical_v82() {
        let package = sample_package(1);
        let (fs_module, fs_reviewed, fs_schema) =
            make_host_service_module(package, "FilesystemHost", &["read", "write"]);
        let discovered_fs =
            discover_semantic_binding_candidates(&fs_module, &[], &fs_reviewed, package);
        assert_eq!(discovered_fs.len(), 1);
        assert_eq!(
            discovered_fs[0].binding().role(),
            AcceptedSemanticBindingRole::FilesystemHostService
        );
        assert_eq!(
            discovered_fs[0].binding().normalized_schema_digest(),
            fs_schema.identity_digest()
        );

        let mut perm_ids = terminal_psi::TerminalIdentityTableBuilder::default();
        let rows = filesystem_host_permission_rows(&fs_schema, &mut perm_ids).unwrap();
        let accepted_fs = discovered_fs[0]
            .binding()
            .clone()
            .with_terminal_authority_permissions(rows, &perm_ids.build())
            .unwrap();
        let projected_fs = project_terminal_permissions(
            &fs_module,
            &[],
            &fs_reviewed,
            [&accepted_fs],
            TargetProfile::WindowsX64,
        )
        .expect("valid FilesystemHostService binding must project cleanly");
        assert_eq!(projected_fs.len(), 1);
        assert_eq!(projected_fs[0].permissions.len(), 2);

        let terminal_policy = PackagePolicyTerminalPermissions {
            package,
            target: TargetProfile::WindowsX64,
            services: projected_fs,
        };
        let (encoded, _) = terminal_policy
            .acceptance_rows_with_limits(review_evidence::record::PackagePolicyRowLimits::default())
            .expect("projected terminal permissions must encode to canonical TerminalPermission lock rows");
        assert!(encoded.iter().any(|row| {
            row.kind() == review_evidence::record::PackagePolicyRowKind::TerminalPermission
        }));

        let (console_module, console_reviewed, console_plan) = make_console_plan_fixture(package);
        let discovered_console = discover_semantic_binding_candidates(
            &console_module,
            std::slice::from_ref(&console_plan),
            &console_reviewed,
            package,
        );
        assert_eq!(discovered_console.len(), 1);
        assert_eq!(
            discovered_console[0].binding().role(),
            AcceptedSemanticBindingRole::ConsoleIo
        );
        assert_eq!(
            discovered_console[0]
                .binding()
                .selected_provider_plan_digest(),
            Some(console_plan.identity_digest())
        );
        let projected_console = project_terminal_permissions(
            &console_module,
            std::slice::from_ref(&console_plan),
            &console_reviewed,
            [discovered_console[0].binding()],
            TargetProfile::WindowsX64,
        )
        .expect("valid ConsoleIo binding must project cleanly");
        assert_eq!(projected_console.len(), 1);
        assert_eq!(projected_console[0].permissions.len(), 1);
    }

    #[test]
    fn negative_twins_fail_closed_on_digest_mismatch_duplicates_and_unmatched_services() {
        let package = sample_package(2);
        let (fs_module, fs_reviewed, fs_schema) =
            make_host_service_module(package, "FilesystemHost", &["read"]);

        // 1. Wrong schema digest must fail closed.
        let wrong_schema_binding = AcceptedSemanticBinding::new_service(
            AcceptedSemanticBindingRole::FilesystemHostService,
            package,
            "FilesystemHost",
            ServiceSchemaDigest::from_digest([0xAB; 32]),
        )
        .unwrap();
        assert!(
            project_terminal_permissions(
                &fs_module,
                &[],
                &fs_reviewed,
                [&wrong_schema_binding],
                TargetProfile::WindowsX64,
            )
            .is_err()
        );

        // 2. Wrong plan digest for plan-bound role must fail closed.
        let (console_module, console_reviewed, console_plan) = make_console_plan_fixture(package);
        let wrong_plan_binding = AcceptedSemanticBinding::new(
            AcceptedSemanticBindingRole::ConsoleIo,
            package,
            "WindowsConsoleIo",
            console_plan.schema_identity_digest(),
            ProviderPlanDigest::from_digest([0xCD; 32]),
        )
        .unwrap();
        assert!(
            project_terminal_permissions(
                &console_module,
                std::slice::from_ref(&console_plan),
                &console_reviewed,
                [&wrong_plan_binding],
                TargetProfile::WindowsX64,
            )
            .is_err()
        );

        // 3. Duplicate role or conflicting bindings for the same service must fail closed.
        let valid_fs = AcceptedSemanticBinding::new_service(
            AcceptedSemanticBindingRole::FilesystemHostService,
            package,
            "FilesystemHost",
            fs_schema.identity_digest(),
        )
        .unwrap();
        let conflicting_time_same_service = AcceptedSemanticBinding::new_service(
            AcceptedSemanticBindingRole::TimeHostService,
            package,
            "FilesystemHost",
            fs_schema.identity_digest(),
        )
        .unwrap();
        assert!(
            project_terminal_permissions(
                &fs_module,
                &[],
                &fs_reviewed,
                [&valid_fs, &valid_fs],
                TargetProfile::WindowsX64,
            )
            .is_err()
        );
        assert!(
            project_terminal_permissions(
                &fs_module,
                &[],
                &fs_reviewed,
                [&valid_fs, &conflicting_time_same_service],
                TargetProfile::WindowsX64,
            )
            .is_err()
        );

        // 4. Detached permission naming a method absent from the schema must fail closed.
        let mut bad_ids = terminal_psi::TerminalIdentityTableBuilder::default();
        let nonexistent = bad_ids.intern("FilesystemHost::nonexistent_method");
        let detached_perm = ServiceTerminalAuthorityPermission::new(
            fs_schema.identity_digest(),
            nonexistent,
            TerminalAuthorityDisposition::from_classes([]),
        );
        let detached_binding = valid_fs
            .with_terminal_authority_permissions(vec![detached_perm], &bad_ids.build())
            .unwrap();
        assert!(
            project_terminal_permissions(
                &fs_module,
                &[],
                &fs_reviewed,
                [&detached_binding],
                TargetProfile::WindowsX64,
            )
            .is_err()
        );
    }
}
