// Projects accepted boundary service declarations and selected provider plans into
// canonical policy records. `reviewed_services` joins each published `TerminalModule`
// service to its unique boundary trait via `PackageDeclarations::service_owners`, and
// `selected_provider_plans` matches each selected provider plan against active
// target selections and resolves every method signature and authority reach.

// Only pure-Omega `CheckedAdapter` bindings without method claims are admitted here.
// Service inheritance and native/foreign bindings (`Import`, `Syscall`, `FunctionField`,
// `CompilerIntrinsic`) fail closed until their dedicated policy projections are wired.

mod structural_data;

use super::super::{
    callables,
    declarations::{nominal_identity_from_parts, unavailable},
    services::ReviewedService,
};
use application_identity::type_identity::{
    encoding::{atom, compound},
    schema_region,
    vocabulary::{ArrayLengthForm, Label, TypeForm},
};
use build_providers::plans::ProviderBinding;
use diagnostics::Diagnostic;
use review_evidence::record::*;
use semantic_vocabulary::{PackageKeyIdentity, ServiceId, source_selections::ProductTarget};
use source_compiler::{
    compile_product::{PackageDeclarations, ReviewedProduct},
    representations::source_inputs::SourceMap,
};
use syntax_trees::{
    item::{ConformanceMember, Item, TypeParameter},
    types::{TypeReferenceHandle, TypeReferenceNode},
};
use target::TargetProfile;
use terminal_psi::TerminalModule;

/// Executed acceptances are inventory even when no public provider plan survives.
pub(in crate::planning::package_review) fn boundary_grants(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    grants: &[source_compiler::compile_product::SideTableAuthoredRootGrant],
    exact_toolchain_sources: &[(source_text::SourceId, [u8; 32])],
    package: PackageKeyIdentity,
) -> Result<Vec<PackagePolicyBoundaryGrant>, Vec<Diagnostic>> {
    use source_compiler::compile_product::SideTableRootGrantSubject;
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    let mut inventory = Vec::with_capacity(grants.len());
    for grant in grants {
        let mut authors = ast.root_item_handles().iter().copied().filter(|&handle| {
            syntax.resolved.item_symbol(&syntax.dense_index, handle)
                == Some(grant.selecting_machine)
        });
        let (Some(author), None) = (authors.next(), authors.next()) else {
            return Err(unavailable("one boundary grant issuer"));
        };
        let Item::Machine(machine) = ast.root_item(author) else {
            return Err(unavailable("a boundary grant issued by a machine"));
        };
        let issuer_file = files
            .file_at(machine.name.source_span())
            .filter(|file| {
                file.package_identity == Some(package)
                    && file.dependency_scope == source_provenance::DependencyScope::Build
            })
            .ok_or_else(|| unavailable("a local Build grant issuer"))?;
        let subject_file = files
            .file_at(grant.declaration_span)
            .filter(|file| {
                files.source_is_selected(file.source_id)
                    && file.dependency_scope == source_provenance::DependencyScope::Product
            })
            .ok_or_else(|| unavailable("a selected boundary grant subject"))?;
        let issuer = format!(
            "{}::{}",
            issuer_file.logical_filename().map_err(unavailable)?,
            machine.name.as_str(ast)
        );
        let subject = format!(
            "{}::{}",
            subject_file.logical_filename().map_err(unavailable)?,
            grant.declaration_path
        );
        inventory.push(PackagePolicyBoundaryGrant {
            issuer: nominal_identity_from_parts(issuer_file, &issuer, exact_toolchain_sources)?,
            kind: match grant.subject {
                SideTableRootGrantSubject::Provider { .. } => {
                    PackagePolicyBoundaryGrantKind::Provider
                }
                SideTableRootGrantSubject::BoundaryRequirement { .. } => {
                    PackagePolicyBoundaryGrantKind::BoundaryRequirement
                }
                SideTableRootGrantSubject::AcceptedMachine { .. } => {
                    PackagePolicyBoundaryGrantKind::AcceptedMachine
                }
            },
            subject: nominal_identity_from_parts(subject_file, &subject, exact_toolchain_sources)?,
            application: grant.application.as_deref().map(str::to_owned),
        });
    }
    inventory.sort_unstable();
    inventory.dedup();
    Ok(inventory)
}

/// Resolve the reviewed surface name of a published service directly from
/// [`ReviewedService`] metadata without reading `TypedTrees`.
pub(in crate::planning::package_review) fn surface_service_name_from_reviewed(
    service: &ReviewedService,
) -> &str {
    service
        .identity
        .application
        .as_ref()
        .map_or(service.identity.declaration.path.as_str(), |application| {
            application.canonical.as_str()
        })
}

/// Join every published service in `module.interfaces.services` to its exact
/// checked boundary trait declaration via `declarations.service_owners`.
pub(in crate::planning::package_review) fn reviewed_services(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    module: &TerminalModule,
    exact_toolchain_sources: &[(source_text::SourceId, [u8; 32])],
) -> Result<Vec<ReviewedService>, Vec<Diagnostic>> {
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    let mut reviewed = Vec::with_capacity(module.interfaces.services.len());
    for service in &module.interfaces.services {
        let incomplete = || unavailable("the checked service declaration");
        if service.parents.iter().any(|parent_id| {
            !module
                .interfaces
                .services
                .iter()
                .any(|candidate| candidate.id == *parent_id)
        }) {
            return Err(incomplete());
        }
        // `ServiceId` is 1-based while `service_owners` is a dense 0-based table.
        let Some(owner_raw) = declarations
            .service_owners
            .get((service.id.get() - 1) as usize)
            .copied()
            .flatten()
        else {
            if let Some(intrinsic_name @ ("MachineControl" | "PortIo")) =
                module.identities.text(service.identity)
            {
                let mut digest = [0u8; 32];
                for (index, byte) in b"core/hardware/assembly.omg".iter().enumerate() {
                    digest[index] = *byte;
                }
                let declaration = PackageReviewNominalIdentity {
                    owner: PackageReviewNominalOwner::ToolchainSource(
                        PackageReviewToolchainSourceIdentity { digest },
                    ),
                    path: format!("core/hardware/assembly.omg::{intrinsic_name}"),
                };
                reviewed.push(ReviewedService {
                    id: service.id,
                    identity: PackageReviewServiceIdentity {
                        declaration,
                        application: None,
                    },
                });
                continue;
            }
            return Err(incomplete());
        };
        let mut matches = ast.root_item_handles().iter().copied().filter(|&handle| {
            syntax
                .resolved
                .item_symbol(&syntax.dense_index, handle)
                .map(|symbol| symbol.raw())
                == Some(owner_raw)
        });
        let (Some(handle), None) = (matches.next(), matches.next()) else {
            return Err(incomplete());
        };
        let Item::Trait(definition) = ast.root_item(handle) else {
            return Err(incomplete());
        };
        if !definition.lifetime_parameters.is_empty() {
            return Err(incomplete());
        }
        let file = files
            .file_at(definition.name.source_span())
            .filter(|file| files.source_is_selected(file.source_id))
            .ok_or_else(incomplete)?;
        let path = if file.origin.is_toolchain() {
            definition.name.as_str(ast).to_owned()
        } else {
            let logical = file.logical_filename().map_err(unavailable)?;
            format!("{logical}::{}", definition.name.as_str(ast))
        };
        let declaration = nominal_identity_from_parts(file, &path, exact_toolchain_sources)?;
        let application = if !definition.type_parameters.is_empty() {
            let service_text = module
                .identities
                .text(service.identity)
                .ok_or_else(incomplete)?;
            if service_text.starts_with("trait-application(")
                && !service_text.ends_with(",arguments(),lifetimes())")
                && application_identity::type_identity::validate_trait_application(service_text)
                    .is_ok()
            {
                Some(PackageReviewTypeIdentity {
                    canonical: service_text.to_owned(),
                })
            } else {
                None
            }
        } else {
            None
        };
        reviewed.push(ReviewedService {
            id: service.id,
            identity: PackageReviewServiceIdentity {
                declaration,
                application,
            },
        });
    }
    Ok(reviewed)
}

fn build_service_trait_name(service_identity: &str) -> Option<&str> {
    if !service_identity.starts_with("trait-application(") {
        return Some(service_identity);
    }
    application_identity::type_identity::validate_trait_application(service_identity).ok()?;
    let inner = service_identity
        .strip_prefix("trait-application(declaration(nominal\\(toolchain-owner\\,path\\(")?
        .strip_suffix("\\)\\)),arguments(),lifetimes())")?;
    if inner.is_empty()
        || inner.contains('\\')
        || inner.contains('(')
        || inner.contains(')')
        || inner.contains(',')
    {
        return None;
    }
    Some(inner)
}

/// Join every published service in `build_module.interfaces.services` (such as
/// `BuildRequestOperations` / `BuildBindingOperations` / `BuildFilesystemOperations`)
/// to its unique checked boundary trait declaration in the admitted AST.
pub(in crate::planning::package_review) fn reviewed_build_services(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    build_module: &TerminalModule,
    exact_toolchain_sources: &[(source_text::SourceId, [u8; 32])],
) -> Result<Vec<ReviewedService>, Vec<Diagnostic>> {
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    let mut reviewed = Vec::with_capacity(build_module.interfaces.services.len());
    for service in &build_module.interfaces.services {
        let incomplete = || unavailable("a checked Build service declaration");
        if service.parents.iter().any(|parent_id| {
            !build_module
                .interfaces
                .services
                .iter()
                .any(|candidate| candidate.id == *parent_id)
        }) {
            return Err(incomplete());
        }
        let raw_service_name = build_module
            .identities
            .text(service.identity)
            .ok_or_else(incomplete)?;
        let service_name = build_service_trait_name(raw_service_name).ok_or_else(incomplete)?;
        let mut matched_handles: Vec<_> = ast
            .root_item_handles()
            .iter()
            .copied()
            .filter(|&handle| {
                let Item::Trait(definition) = ast.root_item(handle) else {
                    return false;
                };
                definition.is_boundary
                    && definition.name.as_str(ast) == service_name
                    && files
                        .file_at(definition.name.source_span())
                        .is_some_and(|file| {
                            files.source_is_selected(file.source_id) && file.origin.is_toolchain()
                        })
            })
            .collect();
        if matched_handles.len() > 1 {
            matched_handles.retain(|&handle| {
                let Item::Trait(definition) = ast.root_item(handle) else {
                    return false;
                };
                files
                    .file_at(definition.name.source_span())
                    .is_some_and(|file| {
                        file.dependency_scope == source_provenance::DependencyScope::Build
                    })
            });
        }
        let [handle] = matched_handles.as_slice() else {
            return Err(incomplete());
        };
        let handle = *handle;
        let Item::Trait(definition) = ast.root_item(handle) else {
            return Err(incomplete());
        };
        if !definition.lifetime_parameters.is_empty() || !definition.type_parameters.is_empty() {
            return Err(incomplete());
        }
        let file = files
            .file_at(definition.name.source_span())
            .filter(|file| files.source_is_selected(file.source_id))
            .ok_or_else(incomplete)?;
        let path = if file.origin.is_toolchain() {
            definition.name.as_str(ast).to_owned()
        } else {
            let logical = file.logical_filename().map_err(unavailable)?;
            format!("{logical}::{}", definition.name.as_str(ast))
        };
        let declaration = nominal_identity_from_parts(file, &path, exact_toolchain_sources)?;
        reviewed.push(ReviewedService {
            id: service.id,
            identity: PackageReviewServiceIdentity {
                declaration,
                application: None,
            },
        });
    }
    Ok(reviewed)
}

/// Project pure-Omega `CheckedAdapter` and evaluated native Build (`Import`,
/// `Syscall`, `FunctionField`) selected provider plans into
/// `PackagePolicyProviderPlan` records. Returns the canonical plans and the
/// set of `ServiceId`s covered by those plans.
#[allow(clippy::too_many_arguments)]
pub(in crate::planning::package_review) fn selected_provider_plans(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    module: &TerminalModule,
    checked: &ReviewedProduct,
    providers: &compiler::ReviewedPackageProviders,
    reviewed_services: &[ReviewedService],
    projected_native: &super::native_bindings::ProjectedNativeBindings,
    build_identity: &PackageReviewNominalIdentity,
    build_callable_identity: &str,
    exact_toolchain_sources: &[(source_text::SourceId, [u8; 32])],
    package: PackageKeyIdentity,
    target: TargetProfile,
) -> Result<(Vec<PackagePolicyProviderPlan>, Vec<ServiceId>), Vec<Diagnostic>> {
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    let raw_plans = providers.providers.plans().plans();
    let target_product = ProductTarget::from_canonical_name(target.target_name());
    let explicit_selections: Vec<_> = checked
        .prepared
        .providers
        .iter()
        .filter(|selection| {
            selection.target.is_none()
                || (target_product.is_some() && selection.target == target_product)
        })
        .collect();
    let default_selections: Vec<_> = checked
        .prepared
        .default_providers
        .iter()
        .filter(|selection| {
            selection.target.is_none()
                || (target_product.is_some() && selection.target == target_product)
        })
        .collect();
    if raw_plans.is_empty() {
        return Ok((Vec::new(), Vec::new()));
    }

    let mut plans = Vec::with_capacity(raw_plans.len());
    let mut covered_services = Vec::new();
    for plan in raw_plans {
        let incomplete = || {
            unavailable(format!(
                "the complete selected provider plan `{}`",
                plan.name
            ))
        };
        if plan.target.as_ref() != target.target_name() || plan.rows.is_empty() {
            return Err(incomplete());
        }
        let schema_name = plan
            .schema
            .declaration
            .identities
            .text(plan.schema.declaration.trait_name);
        fn short_name(path: &str) -> &str {
            let trimmed = path.split('<').next().unwrap_or(path);
            trimmed.rsplit("::").next().unwrap_or(trimmed)
        }
        let is_native_build_plan = plan.rows.iter().all(|row| {
            matches!(
                row.binding,
                ProviderBinding::Import { .. }
                    | ProviderBinding::Syscall { .. }
                    | ProviderBinding::FunctionField { .. }
            )
        });
        if is_native_build_plan {
            let mut service_matches = reviewed_services.iter().filter(|service| {
                let surface = surface_service_name_from_reviewed(service);
                surface == schema_name
                    || short_name(surface) == short_name(schema_name)
                    || short_name(&service.identity.declaration.path) == short_name(schema_name)
            });
            let (Some(reviewed_service), None) = (service_matches.next(), service_matches.next())
            else {
                return Err(incomplete());
            };
            let schema_declaration = reviewed_service.identity.declaration.clone();
            covered_services.push(reviewed_service.id);
            let mut methods = Vec::with_capacity(plan.rows.len());
            let mut rows = Vec::with_capacity(plan.rows.len());
            for row in &plan.rows {
                let mut requirement = schema_declaration.clone();
                requirement.path.push_str("::");
                requirement.path.push_str(&row.method);
                let matched_native = projected_native
                    .bindings
                    .iter()
                    .find(|binding| binding.method.requirement == requirement)
                    .ok_or_else(incomplete)?;
                let (projected_binding, producer) =
                    super::native_bindings::plan_row_native_binding(
                        &row.binding,
                        build_identity,
                        build_callable_identity,
                        package,
                        target,
                    )?;
                methods.push(matched_native.method.clone());
                rows.push(PackagePolicyProviderRow {
                    method: row.method.as_ref().to_owned(),
                    requirement,
                    requirement_application: None,
                    realization: None,
                    native_build: Some(producer),
                    requirement_lifetime_partition: row.requirement_lifetime_partition.clone(),
                    admitted_same_stack_bytes: row.admitted_same_stack_bytes,
                    binding: projected_binding,
                    compiler_intrinsic_execution: None,
                    installation_reach: None,
                });
            }
            methods.sort_by(|left, right| left.requirement.cmp(&right.requirement));
            rows.sort_by(|left, right| left.requirement.cmp(&right.requirement));
            plans.push(PackagePolicyProviderPlan {
                plan_name: plan.name.as_ref().to_owned(),
                realizing_package: plan.origin_package_identity.or(Some(package)),
                schema_declaration,
                schema_application: reviewed_service.identity.application.clone(),
                provider_type: plan.provider_type.as_ref().to_owned(),
                provider_type_declaration: None,
                provider_application: None,
                target: plan.target.as_ref().to_owned(),
                methods,
                rows,
                grants: Vec::new(),
            });
            continue;
        }
        let selection_matches_schema =
            |selection: &source_compiler::compile_product::SideTableProviderSelection| {
                if selection.subject.path.as_ref() == schema_name
                    || short_name(&selection.subject.path) == short_name(schema_name)
                {
                    return true;
                }
                if !schema_name.starts_with("trait-application(") {
                    return false;
                }
                let mut matches = ast.root_item_handles().iter().copied().filter(|&handle| {
                    syntax.resolved.item_symbol(&syntax.dense_index, handle)
                        == Some(selection.subject.symbol)
                });
                let (Some(handle), None) = (matches.next(), matches.next()) else {
                    return false;
                };
                let Item::Trait(trait_def) = ast.root_item(handle) else {
                    return false;
                };
                let Some(trait_file) = files
                    .file_at(trait_def.name.source_span())
                    .filter(|file| files.source_is_selected(file.source_id))
                else {
                    return false;
                };
                let Ok(logical) = trait_file.logical_filename() else {
                    return false;
                };
                let trait_path = format!("{}::{}", logical, trait_def.name.as_str(ast));
                let Ok(decl) =
                    nominal_identity_from_parts(trait_file, &trait_path, exact_toolchain_sources)
                else {
                    return false;
                };
                super::native_bindings::canonical_unapplied_trait_key(&decl)
                    .is_ok_and(|key| key == schema_name)
            };
        let matches_plan =
            |selection: &&source_compiler::compile_product::SideTableProviderSelection| {
                (selection.provider.path.as_ref() == plan.provider_type.as_ref()
                    || short_name(&selection.provider.path) == short_name(&plan.provider_type))
                    && selection_matches_schema(selection)
            };
        let mut explicit_matches = explicit_selections.iter().copied().filter(matches_plan);
        let selection = match (explicit_matches.next(), explicit_matches.next()) {
            (Some(selection), None) => selection,
            (None, None) => {
                let mut default_matches = default_selections.iter().copied().filter(matches_plan);
                let (Some(selection), None) = (default_matches.next(), default_matches.next())
                else {
                    return Err(unavailable(format!(
                        "one active provider selection matching `{}` ({schema_name})",
                        plan.provider_type
                    )));
                };
                selection
            }
            _ => {
                return Err(unavailable(format!(
                    "one active provider selection matching `{}` ({schema_name})",
                    plan.provider_type
                )));
            }
        };
        let mut trait_matches = ast.root_item_handles().iter().copied().filter(|&handle| {
            syntax.resolved.item_symbol(&syntax.dense_index, handle)
                == Some(selection.subject.symbol)
        });
        let (Some(trait_handle), None) = (trait_matches.next(), trait_matches.next()) else {
            return Err(incomplete());
        };
        let Item::Trait(trait_def) = ast.root_item(trait_handle) else {
            return Err(incomplete());
        };
        let mut conf_matches = ast.root_item_handles().iter().copied().filter(|&handle| {
            syntax.resolved.item_symbol(&syntax.dense_index, handle)
                == Some(selection.provider.symbol)
        });
        let (Some(conf_handle), None) = (conf_matches.next(), conf_matches.next()) else {
            return Err(incomplete());
        };
        let Item::Conformance(conformance_def) = ast.root_item(conf_handle) else {
            return Err(incomplete());
        };
        if !trait_def.is_boundary
            || !trait_def.lifetime_parameters.is_empty()
            || !conformance_def.lifetime_parameters.is_empty()
            || !conformance_def.trait_lifetime_arguments.is_empty()
        {
            return Err(incomplete());
        }
        if syntax
            .resolved
            .static_conformance_argument(conformance_def.trait_name.source_span())
            != Some((selection.provider.symbol, selection.subject.symbol))
        {
            return Err(incomplete());
        }
        let trait_file = files
            .file_at(trait_def.name.source_span())
            .filter(|file| files.source_is_selected(file.source_id))
            .ok_or_else(incomplete)?;
        let trait_path = format!(
            "{}::{}",
            trait_file.logical_filename().map_err(unavailable)?,
            trait_def.name.as_str(ast)
        );
        let schema_declaration =
            nominal_identity_from_parts(trait_file, &trait_path, exact_toolchain_sources)?;

        let conf_alias = conformance_def.alias.as_ref().ok_or_else(incomplete)?;
        let conf_file = files
            .file_at(conf_alias.source_span())
            .filter(|file| files.source_is_selected(file.source_id))
            .ok_or_else(incomplete)?;
        let conf_path = format!(
            "{}::{}",
            conf_file.logical_filename().map_err(unavailable)?,
            conf_alias.as_str(ast)
        );
        let provider_declaration =
            nominal_identity_from_parts(conf_file, &conf_path, exact_toolchain_sources)?;
        let realizing_package = if matches!(
            provider_declaration.owner,
            PackageReviewNominalOwner::ToolchainSource(_)
        ) {
            None
        } else {
            plan.origin_package_identity.or(Some(package))
        };

        // Record the covered ServiceId if present in `reviewed_services`.
        let matched_service = reviewed_services
            .iter()
            .find(|service| service.identity.declaration == schema_declaration);
        if let Some(service) = matched_service {
            covered_services.push(service.id);
        }

        let trait_type_params = ast.items.type_parameters(trait_def.type_parameters);
        let mut methods = Vec::with_capacity(plan.rows.len());
        let mut rows = Vec::with_capacity(plan.rows.len());
        for row in &plan.rows {
            let ProviderBinding::CheckedAdapter {
                machine_identity,
                machine_package_identity,
            } = &row.binding
            else {
                return Err(unavailable(format!(
                    "a non-adapter binding on provider plan `{}`",
                    plan.name
                )));
            };
            let machine_id_text = plan.identity_text(*machine_identity).to_owned();
            if machine_id_text.is_empty() {
                return Err(incomplete());
            }
            let declared_req_text = plan.identity_text(row.declared_requirement_identity);
            let req_text = plan.identity_text(row.requirement_identity);
            let surface_method = plan
                .schema
                .declaration
                .methods
                .iter()
                .find(|candidate| {
                    plan.schema
                        .declaration
                        .identities
                        .text(candidate.requirement_identity)
                        == declared_req_text
                })
                .or_else(|| {
                    plan.schema
                        .declaration
                        .methods
                        .iter()
                        .find(|candidate| *candidate.name == *row.method)
                })
                .ok_or_else(|| {
                    unavailable(format!(
                        "surface method `{}` on provider plan `{}`",
                        row.method, plan.name
                    ))
                })?;

            let mut pending_traits = vec![trait_handle];
            let mut visited_traits = Vec::new();
            let mut matched_signatures = Vec::new();
            while let Some(current_handle) = pending_traits.pop() {
                if visited_traits.contains(&current_handle) {
                    continue;
                }
                visited_traits.push(current_handle);
                let Item::Trait(current_trait) = ast.root_item(current_handle) else {
                    continue;
                };
                for &sig_handle in ast.items.state_signatures(current_trait.machines) {
                    let sig = ast.items.state_signature(sig_handle);
                    if sig.name.as_str(ast) == row.method.as_ref() {
                        matched_signatures.push(sig);
                    }
                }
                for &parent_ref in ast
                    .type_references
                    .type_reference_handles(current_trait.parents)
                {
                    if let Some(parent_symbol) =
                        syntax.resolved.type_symbol(&syntax.dense_index, parent_ref)
                    {
                        for &item_handle in ast.root_item_handles() {
                            if syntax
                                .resolved
                                .item_symbol(&syntax.dense_index, item_handle)
                                == Some(parent_symbol)
                                && !visited_traits.contains(&item_handle)
                            {
                                pending_traits.push(item_handle);
                            }
                        }
                    }
                }
            }
            let [signature] = matched_signatures.as_slice() else {
                return Err(incomplete());
            };
            let signature = *signature;
            let conf_machine = ast
                .items
                .conformance_members(conformance_def.members)
                .iter()
                .find_map(|member| match member {
                    ConformanceMember::Machine(machine)
                        if machine.name.as_str(ast) == row.method.as_ref() =>
                    {
                        Some(machine)
                    }
                    ConformanceMember::Machine(_)
                    | ConformanceMember::TraitDefault { .. }
                    | ConformanceMember::Synthesized(_)
                    | ConformanceMember::Selection { .. } => None,
                });
            let conf_state = conf_machine.and_then(|machine| {
                ast.items
                    .state_handles(machine.states)
                    .first()
                    .map(|&handle| ast.items.state(handle))
            });
            let sig_type_params = ast.items.type_parameters(signature.type_parameters);
            let mut static_parameters = Vec::new();
            for param in sig_type_params {
                match param.kind {
                    syntax_trees::item::TypeParameterKind::Type => {
                        static_parameters.push(PackagePolicyTypeParameter {
                            kind: PackagePolicyTypeParameterKind::Type,
                            bounds: PackageReviewDataProperties {
                                multiplicity: param.bounds.multiplicity,
                            },
                        });
                    }
                    syntax_trees::item::TypeParameterKind::Const { type_reference }
                    | syntax_trees::item::TypeParameterKind::Value { type_reference } => {
                        let canonical =
                            callables::declared_type(declarations, files, type_reference, None)?;
                        static_parameters.push(PackagePolicyTypeParameter {
                            kind: PackagePolicyTypeParameterKind::Const(
                                PackageReviewTypeIdentity { canonical },
                            ),
                            bounds: PackageReviewDataProperties {
                                multiplicity: param.bounds.multiplicity,
                            },
                        });
                    }
                    syntax_trees::item::TypeParameterKind::Implementation
                    | syntax_trees::item::TypeParameterKind::Proof { .. }
                    | syntax_trees::item::TypeParameterKind::Machine { .. }
                    | syntax_trees::item::TypeParameterKind::Proposition { .. }
                    | syntax_trees::item::TypeParameterKind::SomeType => return Err(incomplete()),
                }
            }

            let source_params = ast.items.state_parameters(signature.parameters);
            let conf_params = conf_state.map(|state| ast.items.state_parameters(state.parameters));
            if source_params.len() != surface_method.parameter_count {
                return Err(incomplete());
            }
            let use_conf_signature = conf_machine.is_some()
                && conf_params.is_some_and(|list| list.len() == source_params.len());
            let active_lifetime_names = if use_conf_signature {
                &conf_machine.unwrap().lifetime_parameters
            } else {
                &signature.lifetime_parameters
            };
            let active_sig_type_params = if use_conf_signature {
                ast.items
                    .type_parameters(conf_machine.unwrap().type_parameters)
            } else {
                sig_type_params
            };
            let mut lifetimes = ProviderRegions {
                names: active_lifetime_names,
                count: active_lifetime_names.len(),
            };
            let mut parameters = Vec::with_capacity(source_params.len());
            for (index, &param_handle) in source_params.iter().enumerate() {
                let param = ast.items.state_parameter(param_handle);
                // Prefer the conformance member's parameter type when present so
                // concrete specializations on the provider override the trait's abstract type.
                let preferred_ref = if use_conf_signature {
                    conf_params
                        .and_then(|list| list.get(index))
                        .map(|&handle| ast.items.state_parameter(handle).type_reference)
                        .unwrap_or(param.type_reference)
                } else {
                    param.type_reference
                };
                let canonical = provider_member_type(
                    declarations,
                    files,
                    trait_type_params,
                    active_sig_type_params,
                    preferred_ref,
                    &mut lifetimes,
                    false,
                    0,
                )?;
                parameters.push(PackageReviewSignatureParameter {
                    name: param.name.as_str(ast).to_owned(),
                    type_identity: PackageReviewTypeIdentity { canonical },
                    is_const: param.is_const,
                    is_mutable: param.is_mutable,
                });
            }
            let result = if surface_method.has_result {
                let preferred_ref = if use_conf_signature {
                    conf_state
                        .map(|state| state.return_type)
                        .filter(|handle| handle.is_valid())
                        .unwrap_or(signature.return_type)
                } else {
                    signature.return_type
                };
                if !preferred_ref.is_valid() {
                    return Err(incomplete());
                }
                let canonical = provider_member_type(
                    declarations,
                    files,
                    trait_type_params,
                    active_sig_type_params,
                    preferred_ref,
                    &mut lifetimes,
                    true,
                    0,
                )?;
                Some(PackageReviewTypeIdentity { canonical })
            } else {
                None
            };
            let requirement_lifetime_parameter_count =
                u32::try_from(lifetimes.count).map_err(|_| incomplete())?;

            let mut requirement = schema_declaration.clone();
            requirement.path.push_str("::");
            requirement.path.push_str(&row.method);
            if req_text.is_empty() || declared_req_text.is_empty() {
                return Err(incomplete());
            }
            // Separate closed instances even when each already owns its
            // declared identity. Identical keys must still collide.
            if req_text != declared_req_text
                || plan.rows.iter().any(|other| {
                    other.method == row.method
                        && other.requirement_identity != row.requirement_identity
                })
            {
                requirement.path.push_str("::");
                requirement.path.push_str(req_text);
            }
            let mut realization = provider_declaration.clone();
            realization.path.push_str("::");
            realization.path.push_str(&row.method);

            let mut authority_reach = Vec::new();
            for reach_name in &surface_method.service_reach {
                let Some(service) = module
                    .interfaces
                    .services
                    .iter()
                    .find(|service| module.identities.text(service.identity) == Some(reach_name))
                    .and_then(|service| {
                        reviewed_services
                            .iter()
                            .find(|reviewed| reviewed.id == service.id)
                    })
                else {
                    return Err(incomplete());
                };
                authority_reach.push(service.identity.clone());
            }
            authority_reach.sort();
            authority_reach.dedup();

            let mut authority_synchronous_invocations =
                Vec::with_capacity(surface_method.synchronous_invocations.len());
            for invocation in &surface_method.synchronous_invocations {
                match invocation {
                    service_surface::ServiceSynchronousInvocation::Parameter(position) => {
                        authority_synchronous_invocations
                            .push(PackageReviewSynchronousInvocation::Parameter(*position));
                    }
                    service_surface::ServiceSynchronousInvocation::ProjectedParameter {
                        parameter,
                        path,
                    } => {
                        authority_synchronous_invocations.push(
                            PackageReviewSynchronousInvocation::ProjectedParameter {
                                parameter: *parameter,
                                path: path.clone(),
                            },
                        );
                    }
                    service_surface::ServiceSynchronousInvocation::Service(name) => {
                        let Some(service) = module
                            .interfaces
                            .services
                            .iter()
                            .find(|service| {
                                module.identities.text(service.identity) == Some(name.as_ref())
                            })
                            .and_then(|service| {
                                reviewed_services
                                    .iter()
                                    .find(|reviewed| reviewed.id == service.id)
                            })
                        else {
                            return Err(incomplete());
                        };
                        authority_synchronous_invocations.push(
                            PackageReviewSynchronousInvocation::Service(service.identity.clone()),
                        );
                    }
                }
            }
            authority_synchronous_invocations.sort();
            authority_synchronous_invocations.dedup();

            let parameter_type_identities: Vec<String> = surface_method
                .parameter_type_identities
                .iter()
                .map(|&id| plan.schema.declaration.identities.text(id).to_owned())
                .collect();
            let result_type_identity = surface_method.has_result.then(|| {
                plan.schema
                    .declaration
                    .identities
                    .text(surface_method.result_type_identity)
                    .to_owned()
            });

            methods.push(PackagePolicyServiceMethod {
                completion: surface_method.completion,
                name: surface_method.name.to_string(),
                requirement_owner: schema_declaration.clone(),
                requirement: requirement.clone(),
                signature: PackagePolicyServiceSignature {
                    schema_arguments: Vec::new(),
                    schema_lifetime_parameter_count: 0,
                    schema_lifetime_arguments: Vec::new(),
                    application_lifetime_parameter_count: 0,
                    requirement_arguments: Vec::new(),
                    requirement_lifetime_arguments: Vec::new(),
                    requirement_lifetime_parameter_count,
                    static_parameters,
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
                identities: plan.schema.declaration.identities.clone(),
                calling: Vec::new(),
            });
            rows.push(PackagePolicyProviderRow {
                method: row.method.as_ref().to_owned(),
                requirement,
                requirement_application: None,
                realization: Some(realization),
                native_build: None,
                requirement_lifetime_partition: row.requirement_lifetime_partition.clone(),
                admitted_same_stack_bytes: row.admitted_same_stack_bytes,
                binding: PackagePolicyProviderBinding::CheckedAdapter {
                    machine_identity: machine_id_text,
                    machine_package_identity: if realizing_package.is_none() {
                        None
                    } else {
                        machine_package_identity.or(realizing_package)
                    },
                },
                compiler_intrinsic_execution: None,
                installation_reach: None,
            });
        }
        methods.sort_by(|left, right| left.requirement.cmp(&right.requirement));
        if methods
            .windows(2)
            .any(|pair| pair[0].requirement == pair[1].requirement)
        {
            return Err(unavailable("service schema repeats an exact requirement"));
        }
        rows.sort_by(|left, right| left.requirement.cmp(&right.requirement));
        plans.push(PackagePolicyProviderPlan {
            plan_name: plan.name.as_ref().to_owned(),
            realizing_package,
            schema_declaration,
            schema_application: matched_service
                .and_then(|service| service.identity.application.clone()),
            provider_type: plan.provider_type.as_ref().to_owned(),
            provider_type_declaration: Some(provider_declaration),
            provider_application: None,
            target: plan.target.as_ref().to_owned(),
            methods,
            rows,
            grants: checked
                .prepared
                .policy
                .grants
                .iter()
                .find_map(|grant| {
                    use source_compiler::compile_product::SideTableRootGrantSubject;
                    match &grant.subject {
                        SideTableRootGrantSubject::Provider { symbol, .. }
                            if *symbol == selection.provider.symbol
                                && grant.application == selection.provider.application =>
                        {
                            Some(PackageReviewProviderGrantSelectorKind::ProviderApplication(
                                grant.application.as_deref().map(str::to_owned),
                            ))
                        }
                        SideTableRootGrantSubject::Provider { .. }
                        | SideTableRootGrantSubject::BoundaryRequirement { .. }
                        | SideTableRootGrantSubject::AcceptedMachine { .. } => None,
                    }
                })
                .into_iter()
                .collect(),
        });
    }
    plans.sort_by(PackagePolicyProviderPlan::compare_canonical);
    covered_services.sort_unstable();
    covered_services.dedup();
    Ok((plans, covered_services))
}

pub(super) struct ProviderRegions<'a> {
    pub(super) names: &'a [syntax_trees::identifier::Identifier],
    pub(super) count: usize,
}

#[allow(clippy::too_many_arguments)]
pub(super) fn provider_member_type(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    trait_params: &[TypeParameter],
    sig_params: &[TypeParameter],
    reference: TypeReferenceHandle,
    regions: &mut ProviderRegions<'_>,
    result: bool,
    depth: usize,
) -> Result<String, Vec<Diagnostic>> {
    provider_member_type_with_consts(
        declarations,
        files,
        trait_params,
        sig_params,
        &[],
        reference,
        regions,
        result,
        depth,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn provider_member_type_with_consts(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    trait_params: &[TypeParameter],
    sig_params: &[TypeParameter],
    const_substitutions: &[(&str, &str)],
    reference: TypeReferenceHandle,
    regions: &mut ProviderRegions<'_>,
    result: bool,
    depth: usize,
) -> Result<String, Vec<Diagnostic>> {
    if depth > 64 {
        return Err(unavailable("a bounded provider requirement type"));
    }
    let syntax = &declarations.syntax.ast;
    let is_param = |name: &str| {
        trait_params
            .iter()
            .chain(sig_params.iter())
            .any(|param| param.name.as_str(syntax) == name)
    };
    match syntax.type_references.type_reference(reference) {
        TypeReferenceNode::Named(name) if is_param(name.as_str(syntax)) => Ok(compound(
            TypeForm::Named,
            [atom(Label::Name, name.as_str(syntax))],
        )),
        TypeReferenceNode::Reference {
            access,
            referee,
            lifetime,
        } => {
            let ordinal = match lifetime {
                Some(name) => regions
                    .names
                    .iter()
                    .position(|declared| declared.as_str(syntax) == name.as_str(syntax))
                    .ok_or_else(|| unavailable("a declared provider requirement lifetime"))?,
                None if !result => {
                    let ordinal = regions.count;
                    regions.count += 1;
                    ordinal
                }
                None if regions.count == 1 => 0,
                None if regions.count == 0 => {
                    let ordinal = regions.count;
                    regions.count += 1;
                    ordinal
                }
                None => {
                    return Err(unavailable(
                        "a unique input lifetime for the returned provider borrow",
                    ));
                }
            };
            let form = match access {
                language_core::ReferenceAccess::Mutable => TypeForm::MutableReference,
                language_core::ReferenceAccess::WriteOnly => TypeForm::WriteOnlyReference,
                language_core::ReferenceAccess::Shared => TypeForm::Reference,
            };
            Ok(compound(
                form,
                [
                    provider_member_type_with_consts(
                        declarations,
                        files,
                        trait_params,
                        sig_params,
                        const_substitutions,
                        *referee,
                        regions,
                        result,
                        depth + 1,
                    )?,
                    schema_region(ordinal),
                ],
            ))
        }
        TypeReferenceNode::Slice { element_type } => Ok(compound(
            TypeForm::Slice,
            [provider_member_type_with_consts(
                declarations,
                files,
                trait_params,
                sig_params,
                const_substitutions,
                *element_type,
                regions,
                result,
                depth + 1,
            )?],
        )),
        TypeReferenceNode::FixedArray {
            element_type,
            length: syntax_trees::types::FixedArrayLength::Literal(length),
        } => Ok(compound(
            TypeForm::Array,
            [
                provider_member_type_with_consts(
                    declarations,
                    files,
                    trait_params,
                    sig_params,
                    const_substitutions,
                    *element_type,
                    regions,
                    result,
                    depth + 1,
                )?,
                atom(ArrayLengthForm::Literal, &length.to_string()),
            ],
        )),
        TypeReferenceNode::FixedArray {
            element_type,
            length: syntax_trees::types::FixedArrayLength::ConstParameter(name),
        } if is_param(name.as_str(syntax)) => {
            let length_atom = if let Some(&(_, digits)) = const_substitutions
                .iter()
                .find(|&&(param_name, _)| param_name == name.as_str(syntax))
            {
                atom(ArrayLengthForm::Literal, digits)
            } else {
                atom(ArrayLengthForm::ConstParameter, name.as_str(syntax))
            };
            Ok(compound(
                TypeForm::Array,
                [
                    provider_member_type_with_consts(
                        declarations,
                        files,
                        trait_params,
                        sig_params,
                        const_substitutions,
                        *element_type,
                        regions,
                        result,
                        depth + 1,
                    )?,
                    length_atom,
                ],
            ))
        }
        TypeReferenceNode::Constrained { base_type, .. }
            if !sig_params.is_empty()
                || declarations.syntax.type_reference_type(reference).is_none() =>
        {
            provider_member_type_with_consts(
                declarations,
                files,
                trait_params,
                sig_params,
                const_substitutions,
                *base_type,
                regions,
                result,
                depth + 1,
            )
        }
        TypeReferenceNode::Constrained { .. }
        | TypeReferenceNode::FixedArray { .. }
        | TypeReferenceNode::Generic { .. }
        | TypeReferenceNode::StaticSelection(_)
        | TypeReferenceNode::ConstructorCarrier(_)
        | TypeReferenceNode::Callable { .. }
        | TypeReferenceNode::ConstExpression(_)
        | TypeReferenceNode::Named(_)
        | TypeReferenceNode::SomeOpening(_)
        | TypeReferenceNode::Unit => callables::declared_type(declarations, files, reference, None),
    }
}
