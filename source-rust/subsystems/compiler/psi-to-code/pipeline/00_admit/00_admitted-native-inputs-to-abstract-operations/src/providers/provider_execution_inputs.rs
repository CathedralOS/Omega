// Support module for `providers` that normalizes Build native bindings, evaluates
// selected calling policies for reached boundaries, and assembles frozen
// `TargetSupplyExecutionInputs` plus optional package-review state.
use crate::calling_policy_plans::CallingProgram;
use crate::target_supply::TargetSupplyExecutionInputs;
use diagnostics::Diagnostic;
use host_provider_inputs::ProviderExecutionOrigins;
use semantic_vocabulary::BoundaryMachineId;
use std::sync::Arc;

// Logical provider reach lists selectable requirements. A sealed installer
// has no provider to select. Plan the same admitted entries that publication
// will materialize, including handlers installed inside a registrar.
pub(crate) fn inbound_entries(
    module: &terminal_psi::TerminalModule,
) -> impl Iterator<Item = &terminal_psi::TerminalCallbackApplication> {
    module
        .interfaces
        .callback_applications
        .iter()
        .chain(
            module
                .interfaces
                .installed_interrupt_registrations
                .iter()
                .flat_map(|registration| registration.callbacks.iter()),
        )
        .filter(|entry| entry.entry_admitted)
}

pub(crate) fn plan_inputs_and_review(
    origins: ProviderExecutionOrigins,
    profile: target::TargetProfile,
    reached: &[BoundaryMachineId],
    review: Option<provider_demand::PackageReviewRequirements>,
    analyses: &crate::execution::CallAnalysesAccess<'_, '_>,
) -> Result<
    (
        TargetSupplyExecutionInputs,
        Option<crate::package_review::PreparedReview>,
    ),
    Vec<Diagnostic>,
> {
    let refuse = |reason: String| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::NativeRefusalKind::TargetSupplyInvalid),
        ]
    };
    let (artifact, inputs) = origins
        .into_inputs(profile)
        .map_err(|reason| refuse(reason.into()))?;
    let host_provider_inputs::ProviderInstallationInputs {
        bindings,
        package_permissions,
        semantic_bindings,
    } = inputs;
    let module = artifact.semantic_module();
    let mut requirements = Vec::with_capacity(reached.len());
    let mut binding_requirements = Vec::new();
    // Index provider candidates by boundary and collect the requirements that
    // a non-intrinsic external provider realizes, once for every reached boundary.
    let candidate_order =
        if !reached.is_empty() && !module.interfaces.provider_candidates.is_empty() {
            let mut order = module
                .interfaces
                .provider_candidates
                .iter()
                .enumerate()
                .map(|(position, row)| (row.boundary, position))
                .collect::<Vec<_>>();
            if !order.is_sorted() {
                order.sort_unstable();
            }
            order
        } else {
            Vec::new()
        };
    let foreign_requirements =
        if !reached.is_empty() && !module.interfaces.external_providers.is_empty() {
            let mut foreign = module
                .interfaces
                .external_providers
                .iter()
                .filter(|external| {
                    !matches!(
                        external.binding,
                        semantic_vocabulary::ExternalBindingIdentity::CompilerIntrinsic
                    )
                })
                .flat_map(|external| {
                    [
                        module.identities.text(external.realization.callable),
                        module.identities.text(external.requirement_identity),
                    ]
                })
                .flatten()
                .collect::<Vec<_>>();
            if !foreign.is_sorted() {
                foreign.sort_unstable();
            }
            foreign
        } else {
            Vec::new()
        };
    for &identity in reached {
        let boundary = module
            .boundary_machine(identity)
            .ok_or_else(|| refuse("provider input demand names no actual boundary".into()))?;
        let requirement = module
            .identities
            .text(boundary.identity)
            .filter(|text| !text.is_empty())
            .ok_or_else(|| refuse("provider input demand lost its canonical identity".into()))?;
        requirements.push(requirement);
        if !bindings.is_empty() {
            binding_requirements.push((requirement, identity));
        }
        // Closed applications keep their original public ABI coordinate.
        if !candidate_order.is_empty() {
            let first = candidate_order.partition_point(|(boundary, _)| *boundary < identity);
            for (_, position) in candidate_order[first..]
                .iter()
                .take_while(|(boundary, _)| *boundary == identity)
            {
                let candidate = &module.interfaces.provider_candidates[*position];
                requirements.push(
                    module
                        .identities
                        .text(candidate.source_requirement_identity)
                        .filter(|text| !text.is_empty())
                        .ok_or_else(|| {
                            refuse(
                                "provider application lost its public requirement identity".into(),
                            )
                        })?,
                );
            }
        }
        // Non-intrinsic external providers cannot bypass Build binding
        // normalization; refuse any reached requirement still backed only by an
        // unassociated external provider row.
        if !foreign_requirements.is_empty()
            && foreign_requirements.binary_search(&requirement).is_ok()
        {
            return Err(refuse(format!(
                "native requirement `{requirement}` needs its canonical evaluated Build binding association before physical calling inputs can be formed",
            )));
        }
    }
    if requirements.len() > 1 {
        if !requirements.is_sorted() {
            requirements.sort_unstable();
        }
        requirements.dedup();
    }
    if binding_requirements.len() > 1 {
        if !binding_requirements.is_sorted() {
            binding_requirements.sort_unstable();
        }
        binding_requirements.dedup();
    }
    let mut binding_identities = terminal_psi::TerminalIdentityTableBuilder::default();
    let mut native_bindings = Vec::new();
    let mut supplied_boundaries = Vec::new();
    for binding in bindings {
        let materialization = binding.map_err(refuse)?;
        if materialization.target.as_ref() != profile.target_name() {
            return Err(refuse("Build binding belongs to a different target".into()));
        }
        let callable = materialization.requirement_identity.as_ref();
        let first = binding_requirements.partition_point(|(name, _)| *name < callable);
        let Some(&(name, boundary)) = binding_requirements.get(first) else {
            continue;
        };
        if name != callable {
            continue;
        }
        if binding_requirements
            .get(first + 1)
            .is_some_and(|(next, _)| *next == name)
        {
            return Err(refuse(
                "Build binding names competing reached requirements".into(),
            ));
        }
        let schema =
            direct_boundary_bindings::DirectBoundaryLeaf::declared_schema(module, boundary)
                .map_err(refuse)?;
        let declaration = module
            .boundary_machine(boundary)
            .ok_or_else(|| refuse("native binding lost its actual requirement".into()))?;
        if declaration.owner.identity() != schema.declaration {
            return Err(refuse(
                "native binding changes its source declaration owner".into(),
            ));
        }
        let requirement = module
            .identities
            .text(declaration.identity)
            .ok_or_else(|| refuse("native binding lost its canonical requirement".into()))?;
        let evaluated = crate::native_bindings::normalize_native_binding(
            &materialization,
            requirement,
            &declaration
                .declaration
                .as_ref()
                .ok_or_else(|| refuse("native binding lost its checked declaration".into()))?
                .service_declaration,
            &mut binding_identities,
        )
        .map_err(refuse)?;
        if supplied_boundaries
            .last()
            .is_none_or(|last| *last < boundary)
        {
            supplied_boundaries.push(boundary);
        } else {
            let Err(unsupplied) = supplied_boundaries.binary_search(&boundary) else {
                return Err(refuse(
                    "native requirement has competing completed Build supplies".into(),
                ));
            };
            supplied_boundaries.insert(unsupplied, boundary);
        }
        native_bindings.push(crate::target_supply::NormalizedNativeSupply {
            boundary,
            binding: evaluated,
        });
    }
    let calling = CallingProgram::new(Arc::clone(&artifact));
    // Every provider policy runs under the same selection, admitted from no
    // provider plans, so the first one builds the callable projection that
    // the rest reuse.
    let terminal = calling
        .terminal_program()
        .map_err(|error| refuse(error.to_string()))?;
    let authority = package_permissions.as_ref();
    let mut policies = crate::calling_policy_plans::SelectedPolicies::new(
        &calling,
        &terminal,
        profile,
        authority,
        Some(analyses),
    )?;
    let mut provider_schemas = module
        .interfaces
        .provider_selections
        .iter()
        .filter(|choice| choice.target.as_ref() == profile.target_name())
        .map(|choice| (choice.schema_declaration, choice.schema_application))
        .collect::<Vec<_>>();
    // Admitted inbound callbacks, installed interrupt handlers, and
    // foreign shared-library exports (functions and `PrivateCallbackSlot`
    // data-table callbacks) can carry custom `Calling` policies (such as
    // `InterruptEntry` or `WindowsX86_64CCalling`). Include their declaring
    // schemas and requirements so `SelectedPolicies::plan` evaluates them
    // alongside outbound provider and native-binding boundaries.
    let mut foreign_export_boundaries: Vec<BoundaryMachineId> = Vec::new();
    if let Some(publication) = artifact.publication_metadata()
        && !module.interfaces.provider_candidates.is_empty()
    {
        let target_name = profile.target_name();
        let mut exported_machines: Vec<semantic_vocabulary::MachineId> = Vec::new();
        for exported in publication.exported_machines() {
            if exported.target.as_ref() == target_name {
                exported_machines.push(exported.machine);
            }
        }
        for exported in publication.exported_data() {
            if exported.target.as_ref() == target_name {
                for relocation in &exported.relocations {
                    exported_machines.push(relocation.target_machine);
                }
            }
        }
        if !exported_machines.is_empty() {
            if exported_machines.len() > 1 {
                exported_machines.sort_unstable();
                exported_machines.dedup();
            }
            for candidate in &module.interfaces.provider_candidates {
                if exported_machines
                    .binary_search(&candidate.candidate)
                    .is_ok()
                    && module.boundary_calling_abi(candidate.boundary).is_ok()
                {
                    foreign_export_boundaries.push(candidate.boundary);
                }
            }
            if foreign_export_boundaries.len() > 1 {
                foreign_export_boundaries.sort_unstable();
                foreign_export_boundaries.dedup();
            }
        }
    }
    let mut requirements_extended = false;
    let mut callbacks = inbound_entries(module).peekable();
    if callbacks.peek().is_some() || !foreign_export_boundaries.is_empty() {
        let mut schemas_by_application = module
            .interfaces
            .service_schemas
            .iter()
            .map(|schema| (schema.application, schema.declaration))
            .collect::<Vec<_>>();
        if !schemas_by_application.is_sorted() {
            schemas_by_application.sort_unstable();
        }
        let mut schemas_by_name = module
            .interfaces
            .service_schemas
            .iter()
            .filter_map(|schema| {
                module
                    .identities
                    .text(schema.application)
                    .map(|name| (name, schema.declaration, schema.application))
            })
            .collect::<Vec<_>>();
        if !schemas_by_name.is_sorted() {
            schemas_by_name.sort_unstable();
        }
        for boundary in foreign_export_boundaries {
            let abi = module.boundary_calling_abi(boundary).map_err(refuse)?;
            let requirement = module
                .identities
                .text(abi.requirement_identity)
                .filter(|text| !text.is_empty())
                .ok_or_else(|| {
                    refuse("foreign export boundary lost its requirement identity".into())
                })?;
            requirements.push(requirement);
            requirements_extended = true;
            let first = schemas_by_application
                .partition_point(|(candidate, _)| *candidate < abi.declaring_application);
            for (app, decl) in schemas_by_application[first..]
                .iter()
                .take_while(|(candidate, _)| *candidate == abi.declaring_application)
            {
                provider_schemas.push((*decl, *app));
            }
        }
        for callback in callbacks {
            let Some(boundary) = callback.boundary else {
                continue;
            };
            let abi = module.boundary_calling_abi(boundary).map_err(refuse)?;
            let requirement = module
                .identities
                .text(abi.requirement_identity)
                .filter(|text| !text.is_empty())
                .ok_or_else(|| refuse("callback entry lost its requirement identity".into()))?;
            requirements.push(requirement);
            requirements_extended = true;
            let first = schemas_by_application
                .partition_point(|(candidate, _)| *candidate < abi.declaring_application);
            for (app, decl) in schemas_by_application[first..]
                .iter()
                .take_while(|(candidate, _)| *candidate == abi.declaring_application)
            {
                provider_schemas.push((*decl, *app));
            }
            let owner_name = callback.calling_owner_application.as_ref();
            let first_name =
                schemas_by_name.partition_point(|(candidate, _, _)| *candidate < owner_name);
            for (_, decl, app) in schemas_by_name[first_name..]
                .iter()
                .take_while(|(candidate, _, _)| *candidate == owner_name)
            {
                if *app != abi.declaring_application {
                    provider_schemas.push((*decl, *app));
                }
            }
        }
    }
    if requirements_extended && requirements.len() > 1 {
        if !requirements.is_sorted() {
            requirements.sort_unstable();
        }
        requirements.dedup();
    }
    let (calling_applications, settled) =
        policies.plan(&native_bindings, &requirements, &provider_schemas, None)?;
    let review = review.map(|requirements| {
        crate::package_review::prepare(&calling, requirements, |bindings| {
            policies
                .plan(bindings, &[], &[], Some(&settled))
                .and_then(|(_, result)| result.applications_for(bindings))
        })
    });
    let mut external_bindings = Vec::with_capacity(native_bindings.len());
    let mut evaluated_native_bindings = Vec::with_capacity(native_bindings.len());
    let calling_by_req = if native_bindings.is_empty() {
        Vec::new()
    } else {
        let mut by_req = calling_applications
            .iter()
            .enumerate()
            .map(|(position, application)| (&*application.requirement_identity, position))
            .collect::<Vec<_>>();
        if !by_req.is_sorted_by_key(|(requirement, _)| *requirement) {
            by_req.sort_unstable_by_key(|(requirement, _)| *requirement);
        }
        by_req
    };
    for supply in native_bindings {
        let evaluated = supply.binding;
        let schema =
            direct_boundary_bindings::DirectBoundaryLeaf::declared_schema(module, supply.boundary)
                .map_err(refuse)?;
        let abi = direct_boundary_bindings::DirectBoundaryLeaf::declared_calling_abi(
            module,
            supply.boundary,
        )
        .map_err(refuse)?
        .identity(&module.identities)
        .map_err(refuse)?;
        let boundary = module
            .boundary_machine(supply.boundary)
            .ok_or_else(|| refuse("native binding lost its exact boundary".into()))?;
        let requirement = module
            .identities
            .text(boundary.identity)
            .ok_or_else(|| refuse("native binding lost its exact requirement identity".into()))?;
        // Strip a trailing `#<digits>` specialization suffix so we can match
        // back to the unique declared method in the service surface.
        let declared_requirement = abi
            .requirement_identity
            .rsplit_once('#')
            .filter(|(_, suffix)| {
                !suffix.is_empty() && suffix.bytes().all(|byte| byte.is_ascii_digit())
            })
            .map_or(abi.requirement_identity.as_ref(), |(base, _)| base);
        let mut methods = schema.surface.methods.iter().filter(|method| {
            schema.surface.identity_text(method.requirement_identity) == declared_requirement
        });
        let (Some(method), None) = (methods.next(), methods.next()) else {
            return Err(refuse(
                "native binding lost its unique complete service method".into(),
            ));
        };
        let first = calling_by_req
            .partition_point(|(candidate, _)| *candidate < abi.requirement_identity.as_ref());
        let applications = calling_by_req[first..]
            .iter()
            .take_while(|(candidate, _)| *candidate == abi.requirement_identity.as_ref())
            .filter_map(|(_, position)| {
                let application = &calling_applications[*position];
                (application.abi == abi).then(|| application.clone())
            })
            .collect::<Vec<_>>();
        if applications.is_empty() {
            return Err(refuse(
                "native binding has no actual evaluated Calling application".into(),
            ));
        }
        let binding = match &evaluated {
            build_providers::plans::EvaluatedNativeBinding::FunctionField(field) => {
                calling_conventions::ExternalBindingKind::FunctionField(
                    native_binding_admission::resolve_function_field(module, boundary, field)
                        .map_err(refuse)?,
                )
            }
            build_providers::plans::EvaluatedNativeBinding::Import(import) => {
                calling_conventions::ExternalBindingKind::Import {
                    locator: import.locator().clone(),
                }
            }
            build_providers::plans::EvaluatedNativeBinding::Syscall(syscall) => {
                calling_conventions::ExternalBindingKind::Syscall {
                    number: syscall.number(),
                }
            }
        };
        let requirement_arc: std::sync::Arc<str> = std::sync::Arc::from(requirement);
        external_bindings.push(calling_conventions::ExternalBindingRow {
            target_name: std::sync::Arc::from(profile.target_name()),
            trait_name: std::sync::Arc::clone(&requirement_arc),
            method: std::sync::Arc::from(&*method.name),
            requirement_identity: requirement_arc,
            provider_type: std::sync::Arc::from(""),
            calling_applications: applications,
            binding,
        });
        evaluated_native_bindings.push(evaluated);
    }
    let (permission_identities, mut permissions) =
        package_authority_permissions(&semantic_bindings).map_err(refuse)?;
    let mut identities = permission_identities.into_builder();
    let schemas = direct_boundary_bindings::compiler_primitive_schemas(module).map_err(refuse)?;
    let primitives = crate::provider_rows::direct_compiler_primitive_leaves(
        module,
        &schemas,
        profile.target_name(),
        reached.iter().copied(),
    )?;
    let policy = provider_admission::current_terminal_authority_policy();
    for leaf in primitives {
        let execution = match leaf.execution {
            direct_boundary_bindings::DirectBoundaryExecution::Intrinsic(Some(execution)) => {
                execution
            }
            direct_boundary_bindings::DirectBoundaryExecution::CheckedMachine { .. } => continue,
            direct_boundary_bindings::DirectBoundaryExecution::Foreign(_)
            | direct_boundary_bindings::DirectBoundaryExecution::Intrinsic(_) => {
                return Err(refuse(
                    "core primitive lost its exact native execution".into(),
                ));
            }
        };
        let permitted = policy.classify(execution).map_err(|reason| {
            refuse(format!(
                "core primitive has no physical authority classification: {reason:?}"
            ))
        })?;
        for row in &leaf.plan.rows {
            let requirement = leaf.plan.identities.text(row.declared_requirement_identity);
            let permission = build_providers::acceptance::ServiceTerminalAuthorityPermission::new(
                leaf.plan.schema_identity_digest(),
                identities.intern(requirement),
                permitted.clone(),
            );
            if !permissions.contains(&permission) {
                permissions.push(permission);
            }
        }
    }
    Ok((
        TargetSupplyExecutionInputs {
            components: None,
            calling_applications,
            external_bindings,
            evaluated_native_bindings,
            evaluated_binding_identities: binding_identities.build(),
            terminal_authority_permissions: permissions,
            terminal_authority_permission_identities: identities.build(),
        },
        review,
    ))
}

fn package_authority_permissions(
    bindings: &[build_providers::acceptance::AcceptedSemanticBinding],
) -> Result<
    (
        terminal_psi::TerminalIdentityTable,
        Vec<build_providers::acceptance::ServiceTerminalAuthorityPermission>,
    ),
    String,
> {
    let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
    let mut permissions = Vec::new();
    for binding in bindings {
        for permission in binding.terminal_authority_permissions() {
            let requirement = binding
                .terminal_authority_permission_identities()
                .text(permission.requirement_identity())
                .filter(|text| !text.is_empty())
                .ok_or_else(|| {
                    "accepted package permission lost its requirement identity".to_owned()
                })?;
            let mut permission = permission.clone();
            permission.rekey_requirement_identity(identities.intern(requirement));
            if !permissions.contains(&permission) {
                permissions.push(permission);
            }
        }
    }
    Ok((identities.build(), permissions))
}
