// Projects accepted boundary service declarations, selected provider plans,
// local target defaults, and verified target numeric bindings into canonical
// v82 `PackagePolicyProviderPlan` records.
//
// `reviewed_services` joins each published `TerminalModule` service to its
// unique boundary trait via `PackageDeclarations::service_owners` (including
// type- and lifetime-parameterized boundary traits). `selected_provider_plans`
// projects all 5 v82 `PackagePolicyProviderBinding` variants (`CheckedAdapter`,
// `Import`, `Syscall`, `FunctionField`, `CompilerIntrinsic`), lifetime-
// parameterized provider traits/conformances, service inheritance (preserving
// declaring trait `requirement_owner`), method claims, toolchain sealed
// intrinsics, and active local target defaults / private-service selections.
// `project_numeric_bindings` projects every `ReviewedNumericBinding` into a
// canonical `PackagePolicyProviderPlan` with its closed
// `PackageReviewCompilerIntrinsicExecution` or `CheckedAdapter` realization.

mod structural_data;

use super::super::{
    callables,
    declarations::{
        declaration_nominal_identity_with_sources, selected_file_at,
        service_trait_nominal_identity, unavailable, unique_root_item_for_symbol,
    },
    services::ReviewedService,
};
use application_identity::type_identity::{
    encoding::{atom, compound},
    schema_region,
    vocabulary::{ArrayLengthForm, Label, TypeForm},
};
use build_providers::plans::{ProviderBinding, ProviderPlan};
use diagnostics::Diagnostic;
use direct_boundary_bindings::{DirectBoundaryExecution, DirectBoundaryLeaf};
use native_intrinsics::CompilerIntrinsicExecutionIdentity;
use review_evidence::record::*;
use semantic_vocabulary::{
    BoundaryMachineId, PackageKeyIdentity, ServiceId, source_selections::ProductTarget,
};
use source_compiler::{
    compile_product::{PackageDeclarations, ReviewedProduct},
    representations::source_inputs::SourceMap,
};
use syntax_trees::{
    item::{
        ConformanceItem, ConformanceMember, Item, StateSignature, TraitDefinition, TypeParameter,
    },
    types::{TypeReferenceHandle, TypeReferenceNode},
};
use target::TargetProfile;
use terminal_psi::TerminalModule;

fn service_parents_are_published(module: &TerminalModule, parents: &[ServiceId]) -> bool {
    parents.iter().all(|parent_id| {
        module
            .interfaces
            .services
            .iter()
            .any(|candidate| candidate.id == *parent_id)
    })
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
}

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

/// Parses an exact canonical `nominal(package-owner(32:<hex>),path(<path>))` or
/// `nominal(toolchain-source-owner(32:<hex>),path(<path>))` string into a
/// resolved `PackageReviewNominalIdentity`, returning `None` if malformed.
pub(super) fn parse_exact_nominal_identity(raw: &str) -> Option<PackageReviewNominalIdentity> {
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

/// Maps a verified `CompilerIntrinsicExecutionIdentity` into its v82
/// `PackageReviewCompilerIntrinsicExecution` tag.
///
/// WebAssembly sealed intrinsics have no dedicated v82 enum variant and return
/// `Ok(None)` while preserving their exact operation identity in
/// `PackagePolicyProviderBinding::CompilerIntrinsic::machine`. Unrepresented
/// compiler-owned operations fail closed.
pub(super) fn project_compiler_intrinsic_execution(
    execution: CompilerIntrinsicExecutionIdentity,
) -> Result<Option<PackageReviewCompilerIntrinsicExecution>, Vec<Diagnostic>> {
    use CompilerIntrinsicExecutionIdentity as Exec;
    use PackageReviewCompilerIntrinsicExecution as ReviewExec;
    match execution {
        Exec::AccessLifecycle(operation) => Ok(Some(ReviewExec::AccessLifecycle(operation))),
        Exec::StaticInterrupt(operation) => Ok(Some(ReviewExec::StaticInterrupt(operation))),
        Exec::HostedExitProcessI32 => Ok(Some(ReviewExec::HostedExitProcessI32)),
        Exec::HostedWriteByteI32 => Ok(Some(ReviewExec::HostedWriteByteI32)),
        Exec::ProgramImageRetainedSuffixStart => {
            Ok(Some(ReviewExec::ProgramImageRetainedSuffixStart))
        }
        Exec::TaskRegisterActivate => Ok(Some(ReviewExec::TaskRegisterActivate)),
        Exec::TaskRegisterRead => Ok(Some(ReviewExec::TaskRegisterRead)),
        Exec::SegmentReload(kind) => Ok(Some(ReviewExec::SegmentReload(kind))),
        Exec::SegmentRead(register) => Ok(Some(ReviewExec::SegmentRead(register))),
        Exec::AccessorScalarAccess {
            contract,
            placement_commitment,
            access_slot,
            operation,
        } => Ok(Some(ReviewExec::AccessorScalarAccess {
            contract,
            placement_commitment,
            access_slot,
            operation,
        })),
        Exec::BuiltinFunction(function) => Ok(Some(ReviewExec::BuiltinFunction(function))),
        Exec::PrimitiveFloatBinary { operation, format } => {
            Ok(Some(ReviewExec::PrimitiveFloatBinary { operation, format }))
        }
        Exec::PrimitiveIntegerComparison {
            operation,
            integer_type,
        } => Ok(Some(ReviewExec::PrimitiveIntegerComparison {
            operation,
            integer_type,
        })),
        Exec::NamedFloatNegation(format) => Ok(Some(ReviewExec::NamedFloatNegation(format))),
        Exec::NamedFloatConversion {
            source,
            target,
            domain,
        } => Ok(Some(ReviewExec::NamedFloatConversion {
            source,
            target,
            domain,
        })),
        Exec::WasmMemoryGrow
        | Exec::WasmAtomicWait32
        | Exec::WasmAtomicWait64
        | Exec::WasmAtomicNotify
        | Exec::Aarch64ReadDit
        | Exec::Aarch64EnableDit
        | Exec::Aarch64RestoreDit
        | Exec::Aarch64SpeculationBarrier => Ok(None),
        Exec::FixedActivation(_)
        | Exec::AlphaConsoleReadByte
        | Exec::AlphaConsoleWriteByte
        | Exec::CoreResident(_)
        | Exec::CoreResidentPinnedFieldMut
        | Exec::CoreEach(_) => Err(unavailable(
            "a v82 compiler-intrinsic execution representation",
        )),
    }
}

fn is_normalized_lifetime_partition(partition: &[u32]) -> bool {
    let mut next_fresh = 0u32;
    for &ordinal in partition {
        if ordinal > next_fresh {
            return false;
        }
        if ordinal == next_fresh {
            let Some(next) = next_fresh.checked_add(1) else {
                return false;
            };
            next_fresh = next;
        }
    }
    true
}

/// Executed acceptances are inventory even when no public provider plan survives.
pub(in crate::planning::package_review) fn boundary_grants(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    grants: &[source_compiler::compile_product::SideTableAuthoredRootGrant],
    exact_toolchain_sources: &[(source_text::SourceId, [u8; 32])],
    package: PackageKeyIdentity,
) -> Result<Vec<PackagePolicyBoundaryGrant>, Vec<Diagnostic>> {
    use source_compiler::compile_product::SideTableRootGrantSubject;
    let ast = &declarations.syntax.ast;
    let mut inventory = Vec::with_capacity(grants.len());
    for grant in grants {
        let author = unique_root_item_for_symbol(declarations, grant.selecting_machine.raw())
            .ok_or_else(|| unavailable("one boundary grant issuer"))?;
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
        let subject_file = selected_file_at(files, grant.declaration_span)
            .filter(|file| file.dependency_scope == source_provenance::DependencyScope::Product)
            .ok_or_else(|| unavailable("a selected boundary grant subject"))?;
        inventory.push(PackagePolicyBoundaryGrant {
            issuer: declaration_nominal_identity_with_sources(
                issuer_file,
                machine.name.as_str(ast),
                exact_toolchain_sources,
            )?,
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
            subject: declaration_nominal_identity_with_sources(
                subject_file,
                &grant.declaration_path,
                exact_toolchain_sources,
            )?,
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
    let ast = &declarations.syntax.ast;
    let mut reviewed = Vec::with_capacity(module.interfaces.services.len());
    for service in &module.interfaces.services {
        let incomplete = || unavailable("the checked service declaration");
        if !service_parents_are_published(module, &service.parents) {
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
            if let Some(service_text) = module.identities.text(service.identity)
                && let Some(declaration) =
                    toolchain_service_from_schemas_or_boundaries(module, service.id, service_text)
            {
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
        let handle = unique_root_item_for_symbol(declarations, owner_raw).ok_or_else(incomplete)?;
        let Item::Trait(definition) = ast.root_item(handle) else {
            return Err(incomplete());
        };
        let file = selected_file_at(files, definition.name.source_span()).ok_or_else(incomplete)?;
        let declaration = service_trait_nominal_identity(
            file,
            definition.name.as_str(ast),
            exact_toolchain_sources,
        )?;
        let has_parameters =
            !definition.type_parameters.is_empty() || !definition.lifetime_parameters.is_empty();
        let application = if has_parameters {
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

fn toolchain_service_from_schemas_or_boundaries(
    module: &TerminalModule,
    service_id: ServiceId,
    service_text: &str,
) -> Option<PackageReviewNominalIdentity> {
    for boundary in &module.interfaces.boundary_machines {
        if boundary.owning_service != Some(service_id) {
            continue;
        }
        let owner_text = module.identities.text(boundary.owner.identity())?;
        if let Some(parsed) = parse_exact_nominal_identity(owner_text) {
            return Some(parsed);
        }
    }
    parse_exact_nominal_identity(service_text)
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
    let ast = &declarations.syntax.ast;
    let mut reviewed = Vec::with_capacity(build_module.interfaces.services.len());
    for service in &build_module.interfaces.services {
        let incomplete = || unavailable("a checked Build service declaration");
        if !service_parents_are_published(build_module, &service.parents) {
            return Err(incomplete());
        }
        let raw_service_name = build_module
            .identities
            .text(service.identity)
            .ok_or_else(incomplete)?;
        let service_name = build_service_trait_name(raw_service_name).ok_or_else(incomplete)?;
        let mut matched_handles: Vec<_> = declarations
            .boundary_trait_items()
            .iter()
            .copied()
            .filter(|&handle| {
                let Item::Trait(definition) = ast.root_item(handle) else {
                    return false;
                };
                definition.is_boundary
                    && definition.name.as_str(ast) == service_name
                    && selected_file_at(files, definition.name.source_span())
                        .is_some_and(|file| file.origin.is_toolchain())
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
        let Item::Trait(definition) = ast.root_item(*handle) else {
            return Err(incomplete());
        };
        if !definition.lifetime_parameters.is_empty() || !definition.type_parameters.is_empty() {
            return Err(incomplete());
        }
        let file = selected_file_at(files, definition.name.source_span()).ok_or_else(incomplete)?;
        let declaration = service_trait_nominal_identity(
            file,
            definition.name.as_str(ast),
            exact_toolchain_sources,
        )?;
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

#[derive(Clone, Copy)]
pub(in crate::planning::package_review) struct ProviderReviewContext<'a> {
    pub(in crate::planning::package_review) declarations: &'a PackageDeclarations,
    pub(in crate::planning::package_review) files: &'a SourceMap,
    pub(in crate::planning::package_review) module: &'a TerminalModule,
    pub(in crate::planning::package_review) reviewed_services: &'a [ReviewedService],
    pub(in crate::planning::package_review) build_identity: &'a PackageReviewNominalIdentity,
    pub(in crate::planning::package_review) exact_toolchain_sources:
        &'a [(source_text::SourceId, [u8; 32])],
    pub(in crate::planning::package_review) package: PackageKeyIdentity,
    pub(in crate::planning::package_review) target: TargetProfile,
}

fn trait_equals_or_inherits(
    declarations: &PackageDeclarations,
    conformance_trait: u32,
    target_subject: u32,
) -> bool {
    if conformance_trait == target_subject {
        return true;
    }
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    let Some(start_handle) = unique_root_item_for_symbol(declarations, conformance_trait) else {
        return false;
    };
    let mut pending = vec![start_handle];
    let mut visited = Vec::new();
    while let Some(current_handle) = pending.pop() {
        if visited.contains(&current_handle) {
            continue;
        }
        visited.push(current_handle);
        let Item::Trait(trait_def) = ast.root_item(current_handle) else {
            continue;
        };
        for &parent_ref in ast
            .type_references
            .type_reference_handles(trait_def.parents)
        {
            let Some(parent_symbol) = syntax.resolved.type_symbol(&syntax.dense_index, parent_ref)
            else {
                continue;
            };
            if parent_symbol.raw() == target_subject {
                return true;
            }
            if let Some(parent_handle) =
                unique_root_item_for_symbol(declarations, parent_symbol.raw())
                && !visited.contains(&parent_handle)
            {
                pending.push(parent_handle);
            }
        }
    }
    false
}

fn is_valid_provider_static_application(
    provider_declaration: &PackageReviewNominalIdentity,
    application: &str,
) -> bool {
    if !application.starts_with("static-application(const-name(")
        || application_identity::type_identity::validate_static_argument(application).is_err()
    {
        return false;
    }
    let Some(expected_nominal) =
        super::super::declarations::nominal_type_name_from_identity(provider_declaration)
    else {
        return false;
    };
    let expected_prefix = format!("static-application(const-name({expected_nominal}),");
    application.starts_with(&expected_prefix)
}

fn resolve_service_match<'a>(
    reviewed_services: &'a [ReviewedService],
    schema_name: &str,
    schema_declaration: &PackageReviewNominalIdentity,
) -> Option<&'a ReviewedService> {
    let mut exact = reviewed_services.iter().filter(|service| {
        service.identity.declaration == *schema_declaration
            && !service
                .identity
                .application
                .as_ref()
                .is_some_and(|app| app.canonical != schema_name)
    });
    if let (Some(service), None) = (exact.next(), exact.next()) {
        return Some(service);
    }
    let mut by_decl = reviewed_services
        .iter()
        .filter(|service| service.identity.declaration == *schema_declaration);
    match (by_decl.next(), by_decl.next()) {
        (Some(service), None) => Some(service),
        _ => None,
    }
}

/// Project all selected provider plans (`CheckedAdapter`, `Import`, `Syscall`,
/// `FunctionField`, `CompilerIntrinsic`), lifetime-parameterized traits,
/// inherited service methods, and active local target defaults / private-service
/// selections into canonical `PackagePolicyProviderPlan` records.
pub(in crate::planning::package_review) fn selected_provider_plans(
    ctx: ProviderReviewContext<'_>,
    checked: &ReviewedProduct,
    providers: &compiler::ReviewedPackageProviders,
    projected_native: &super::native_bindings::ProjectedNativeBindings,
    build_callable_identity: &str,
) -> Result<
    (
        Vec<PackagePolicyProviderPlan>,
        Vec<ServiceId>,
        Vec<BoundaryMachineId>,
    ),
    Vec<Diagnostic>,
> {
    let ProviderReviewContext {
        declarations,
        files,
        module,
        reviewed_services,
        build_identity: _,
        exact_toolchain_sources,
        package,
        target,
    } = ctx;
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    let raw_plans = providers.providers.plans().plans();
    let row_executions: Vec<&[Option<CompilerIntrinsicExecutionIdentity>]> =
        providers.providers.realization().row_executions().collect();
    if row_executions.len() != raw_plans.len() {
        return Err(unavailable("aligned provider plan execution provenance"));
    }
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

    let mut plans = Vec::with_capacity(raw_plans.len());
    let mut covered_services = Vec::new();
    let mut covered_boundaries = Vec::new();

    for (plan, plan_executions) in raw_plans.iter().zip(row_executions.iter().copied()) {
        let incomplete = || {
            unavailable(format!(
                "the complete selected provider plan `{}`",
                plan.name
            ))
        };
        if plan.target.as_ref() != target.target_name()
            || plan.rows.is_empty()
            || plan_executions.len() != plan.rows.len()
        {
            return Err(incomplete());
        }
        let schema_name = plan
            .schema
            .declaration
            .identities
            .text(plan.schema.declaration.trait_name);
        let is_native_build_plan = plan.rows.iter().all(|row| {
            matches!(
                row.binding,
                ProviderBinding::Import { .. }
                    | ProviderBinding::Syscall { .. }
                    | ProviderBinding::FunctionField { .. }
            )
        });
        if is_native_build_plan {
            let (projected_plan, service_id) = project_native_build_plan(
                ctx,
                plan,
                schema_name,
                projected_native,
                build_callable_identity,
            )?;
            covered_services.push(service_id);
            plans.push(projected_plan);
            continue;
        }
        let is_toolchain_intrinsic_plan = plan.origin_package_identity.is_none()
            && plan
                .rows
                .iter()
                .all(|row| matches!(row.binding, ProviderBinding::CompilerIntrinsic { .. }));
        if is_toolchain_intrinsic_plan {
            let (projected_plan, service_id, boundaries) =
                project_toolchain_intrinsic_plan(ctx, plan, plan_executions, schema_name)?;
            if let Some(id) = service_id {
                covered_services.push(id);
            }
            covered_boundaries.extend(boundaries);
            plans.push(projected_plan);
            continue;
        }

        let resolved_selection = resolve_plan_selection(
            ctx,
            plan,
            schema_name,
            &explicit_selections,
            &default_selections,
        )?;
        let (trait_handle, conf_handle, subject_symbol, provider_symbol, selection_provider_app) =
            resolved_selection;
        let Item::Trait(trait_def) = ast.root_item(trait_handle) else {
            return Err(incomplete());
        };
        let Item::Conformance(conformance_def) = ast.root_item(conf_handle) else {
            return Err(incomplete());
        };
        if !trait_def.is_boundary {
            return Err(incomplete());
        }
        let Some((resolved_conf_sym, resolved_trait_sym)) = syntax
            .resolved
            .static_conformance_argument(conformance_def.trait_name.source_span())
        else {
            return Err(incomplete());
        };
        if resolved_conf_sym.raw() != provider_symbol
            || !trait_equals_or_inherits(declarations, resolved_trait_sym.raw(), subject_symbol)
        {
            return Err(incomplete());
        }
        let trait_file =
            selected_file_at(files, trait_def.name.source_span()).ok_or_else(incomplete)?;
        let schema_declaration = service_trait_nominal_identity(
            trait_file,
            trait_def.name.as_str(ast),
            exact_toolchain_sources,
        )?;

        let conf_alias = conformance_def.alias.as_ref().ok_or_else(incomplete)?;
        let conf_file = selected_file_at(files, conf_alias.source_span()).ok_or_else(incomplete)?;
        let provider_declaration = declaration_nominal_identity_with_sources(
            conf_file,
            conf_alias.as_str(ast),
            exact_toolchain_sources,
        )?;
        let realizing_package = if matches!(
            provider_declaration.owner,
            PackageReviewNominalOwner::ToolchainSource(_)
        ) {
            None
        } else {
            plan.origin_package_identity.or(Some(package))
        };

        let matched_service =
            resolve_service_match(reviewed_services, schema_name, &schema_declaration);
        if let Some(service) = matched_service {
            covered_services.push(service.id);
        }

        let (
            schema_lifetime_parameter_count,
            application_lifetime_parameter_count,
            schema_lifetime_arguments,
        ) = project_plan_lifetime_header(ast, trait_def, conformance_def, &incomplete)?;
        let application_scope = schema_lifetime_parameter_count
            .checked_add(application_lifetime_parameter_count)
            .ok_or_else(incomplete)?;

        let trait_type_params = ast.items.type_parameters(trait_def.type_parameters);
        let mut methods = Vec::with_capacity(plan.rows.len());
        let mut rows = Vec::with_capacity(plan.rows.len());
        for (row, &row_execution) in plan.rows.iter().zip(plan_executions.iter()) {
            if !is_normalized_lifetime_partition(&row.requirement_lifetime_partition) {
                return Err(incomplete());
            }
            let declared_req_text = plan.identity_text(row.declared_requirement_identity);
            let req_text = plan.identity_text(row.requirement_identity);
            if req_text.is_empty() || declared_req_text.is_empty() {
                return Err(incomplete());
            }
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
                .ok_or_else(|| {
                    unavailable(format!(
                        "surface method `{}` on provider plan `{}`",
                        row.method, plan.name
                    ))
                })?;
            if !surface_method.termination_premises.is_empty() {
                return Err(unavailable("provider progress premises"));
            }

            let (declaring_trait_handle, signature) =
                find_unique_inherited_signature(declarations, trait_handle, row.method.as_ref())
                    .ok_or_else(incomplete)?;
            let Item::Trait(declaring_trait_def) = ast.root_item(declaring_trait_handle) else {
                return Err(incomplete());
            };
            let declaring_trait_file =
                selected_file_at(files, declaring_trait_def.name.source_span())
                    .ok_or_else(incomplete)?;
            let requirement_owner = service_trait_nominal_identity(
                declaring_trait_file,
                declaring_trait_def.name.as_str(ast),
                exact_toolchain_sources,
            )?;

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
            let static_parameters = project_provider_static_parameters(
                declarations,
                files,
                sig_type_params,
                &incomplete,
            )?;

            let source_params = ast.items.state_parameters(signature.parameters);
            let conf_params = conf_state.map(|state| ast.items.state_parameters(state.parameters));
            if source_params.len() != surface_method.parameter_count {
                return Err(incomplete());
            }
            let use_conf_signature = conf_machine.is_some()
                && conf_params.is_some_and(|list| list.len() == source_params.len());
            let method_lifetime_names = if use_conf_signature {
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
            let mut combined_lifetimes = Vec::with_capacity(
                trait_def.lifetime_parameters.len()
                    + conformance_def.lifetime_parameters.len()
                    + method_lifetime_names.len(),
            );
            combined_lifetimes.extend_from_slice(&trait_def.lifetime_parameters);
            combined_lifetimes.extend_from_slice(&conformance_def.lifetime_parameters);
            combined_lifetimes.extend_from_slice(method_lifetime_names);
            let mut lifetimes = ProviderRegions {
                names: &combined_lifetimes,
                count: combined_lifetimes.len(),
            };
            let declaring_trait_params = ast
                .items
                .type_parameters(declaring_trait_def.type_parameters);
            let active_trait_params = if declaring_trait_handle == trait_handle {
                trait_type_params
            } else {
                declaring_trait_params
            };
            let mut parameters = Vec::with_capacity(source_params.len());
            for (index, &param_handle) in source_params.iter().enumerate() {
                let param = ast.items.state_parameter(param_handle);
                let preferred_ref = if use_conf_signature {
                    conf_params
                        .and_then(|list| list.get(index))
                        .map(|&handle| ast.items.state_parameter(handle).type_reference)
                        .unwrap_or(param.type_reference)
                } else {
                    param.type_reference
                };
                let canonical = provider_member_type(
                    ProviderMemberTypeContext {
                        declarations,
                        files,
                        trait_params: active_trait_params,
                        sig_params: active_sig_type_params,
                        const_substitutions: &[],
                    },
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
                    ProviderMemberTypeContext {
                        declarations,
                        files,
                        trait_params: active_trait_params,
                        sig_params: active_sig_type_params,
                        const_substitutions: &[],
                    },
                    preferred_ref,
                    &mut lifetimes,
                    true,
                    0,
                )?;
                Some(PackageReviewTypeIdentity { canonical })
            } else {
                None
            };
            let requirement_lifetime_parameter_count = u32::try_from(
                lifetimes
                    .count
                    .checked_sub(application_scope as usize)
                    .ok_or_else(incomplete)?,
            )
            .map_err(|_| incomplete())?;

            let mut requirement = requirement_owner.clone();
            requirement.path.push_str("::");
            requirement.path.push_str(&row.method);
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
            let mut realization_identity = provider_declaration.clone();
            realization_identity.path.push_str("::");
            realization_identity.path.push_str(&row.method);

            let (authority_reach, authority_synchronous_invocations) =
                project_surface_method_authority(
                    module,
                    reviewed_services,
                    surface_method,
                    &incomplete,
                )?;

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

            let (projected_binding, row_realization, row_native_build, row_intrinsic_exec) =
                project_conformance_row_binding(
                    ctx,
                    plan,
                    row,
                    row_execution,
                    realizing_package,
                    &realization_identity,
                    &requirement,
                    projected_native,
                    build_callable_identity,
                )?;

            methods.push(PackagePolicyServiceMethod {
                completion: surface_method.completion,
                name: surface_method.name.to_string(),
                requirement_owner,
                requirement: requirement.clone(),
                signature: PackagePolicyServiceSignature {
                    schema_arguments: Vec::new(),
                    schema_lifetime_parameter_count,
                    schema_lifetime_arguments: schema_lifetime_arguments.clone(),
                    application_lifetime_parameter_count,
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
                realization: row_realization,
                native_build: row_native_build,
                requirement_lifetime_partition: row.requirement_lifetime_partition.clone(),
                admitted_same_stack_bytes: row.admitted_same_stack_bytes,
                binding: projected_binding,
                compiler_intrinsic_execution: row_intrinsic_exec,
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
        let candidate_provider_app = plan
            .application_identity()
            .or(selection_provider_app.as_deref());
        let provider_application = candidate_provider_app
            .filter(|app| is_valid_provider_static_application(&provider_declaration, app))
            .map(|app| PackageReviewTypeIdentity {
                canonical: app.to_owned(),
            });
        plans.push(PackagePolicyProviderPlan {
            plan_name: plan.name.as_ref().to_owned(),
            realizing_package,
            schema_declaration,
            schema_application: matched_service
                .and_then(|service| service.identity.application.clone()),
            provider_type: plan.provider_type.as_ref().to_owned(),
            provider_type_declaration: Some(provider_declaration),
            provider_application,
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
                            if symbol.raw() == provider_symbol
                                && grant.application.as_deref()
                                    == selection_provider_app.as_deref() =>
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

    // Project active local selections, target defaults, and private-service
    // providers that were checked in the module but not materialized into
    // entry-rooted `raw_plans`.
    project_active_unmaterialized_local_plans(
        ctx,
        checked,
        &explicit_selections,
        &default_selections,
        &mut plans,
        &mut covered_services,
        &mut covered_boundaries,
    )?;

    plans.sort_by(PackagePolicyProviderPlan::compare_canonical);
    covered_services.sort_unstable();
    covered_services.dedup();
    covered_boundaries.sort_unstable();
    covered_boundaries.dedup();
    Ok((plans, covered_services, covered_boundaries))
}

fn project_native_build_plan(
    ctx: ProviderReviewContext<'_>,
    plan: &ProviderPlan,
    schema_name: &str,
    projected_native: &super::native_bindings::ProjectedNativeBindings,
    build_callable_identity: &str,
) -> Result<(PackagePolicyProviderPlan, ServiceId), Vec<Diagnostic>> {
    let incomplete = || {
        unavailable(format!(
            "the complete selected provider plan `{}`",
            plan.name
        ))
    };
    let mut service_matches = ctx.reviewed_services.iter().filter(|service| {
        let surface = surface_service_name_from_reviewed(service);
        surface == schema_name
            || short_name(surface) == short_name(schema_name)
            || short_name(&service.identity.declaration.path) == short_name(schema_name)
    });
    let (Some(reviewed_service), None) = (service_matches.next(), service_matches.next()) else {
        return Err(incomplete());
    };
    let schema_declaration = reviewed_service.identity.declaration.clone();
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
            if matches!(row.binding, ProviderBinding::FunctionField { .. }) {
                let producer = matched_native.producer().cloned().ok_or_else(incomplete)?;
                (matched_native.binding.clone(), producer)
            } else {
                super::native_bindings::plan_row_native_binding(
                    &row.binding,
                    ctx.build_identity,
                    build_callable_identity,
                    ctx.package,
                    ctx.target,
                )?
            };
        let mut method = matched_native.method.clone();
        for calling in &mut method.calling {
            calling.boundary_trait = schema_declaration.clone();
        }
        methods.push(method);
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
    Ok((
        PackagePolicyProviderPlan {
            plan_name: plan.name.as_ref().to_owned(),
            realizing_package: plan.origin_package_identity.or(Some(ctx.package)),
            schema_declaration,
            schema_application: reviewed_service.identity.application.clone(),
            provider_type: plan.provider_type.as_ref().to_owned(),
            provider_type_declaration: None,
            provider_application: None,
            target: plan.target.as_ref().to_owned(),
            methods,
            rows,
            grants: Vec::new(),
        },
        reviewed_service.id,
    ))
}

fn project_toolchain_intrinsic_plan(
    ctx: ProviderReviewContext<'_>,
    plan: &ProviderPlan,
    plan_executions: &[Option<CompilerIntrinsicExecutionIdentity>],
    schema_name: &str,
) -> Result<
    (
        PackagePolicyProviderPlan,
        Option<ServiceId>,
        Vec<BoundaryMachineId>,
    ),
    Vec<Diagnostic>,
> {
    let incomplete = || {
        unavailable(format!(
            "the complete toolchain intrinsic provider plan `{}`",
            plan.name
        ))
    };
    let module = ctx.module;
    let reviewed_service = ctx.reviewed_services.iter().find(|service| {
        let surface = surface_service_name_from_reviewed(service);
        surface == schema_name
            || short_name(surface) == short_name(schema_name)
            || short_name(&service.identity.declaration.path) == short_name(schema_name)
    });
    let (schema_declaration, schema_application, service_id) =
        if let Some(service) = reviewed_service {
            (
                service.identity.declaration.clone(),
                service.identity.application.clone(),
                Some(service.id),
            )
        } else if let Some(parsed) = plan
            .provider_declaration
            .as_deref()
            .and_then(parse_exact_nominal_identity)
        {
            let mut schema_decl = parsed;
            schema_decl.path = schema_name.to_owned();
            (schema_decl, None, None)
        } else {
            return Err(incomplete());
        };

    let mut methods = Vec::with_capacity(plan.rows.len());
    let mut rows = Vec::with_capacity(plan.rows.len());
    let mut covered_boundaries = Vec::new();
    for (row, &execution) in plan.rows.iter().zip(plan_executions.iter()) {
        let ProviderBinding::CompilerIntrinsic { machine } = &row.binding else {
            return Err(incomplete());
        };
        if machine.is_empty()
            || !is_normalized_lifetime_partition(&row.requirement_lifetime_partition)
        {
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
            .ok_or_else(incomplete)?;
        if !surface_method.termination_premises.is_empty() {
            return Err(unavailable("provider progress premises"));
        }
        let compiler_intrinsic_execution = execution
            .map(project_compiler_intrinsic_execution)
            .transpose()?
            .flatten();
        let mut requirement = schema_declaration.clone();
        requirement.path.push_str("::");
        requirement.path.push_str(&row.method);
        if req_text != declared_req_text
            || plan.rows.iter().any(|other| {
                other.method == row.method && other.requirement_identity != row.requirement_identity
            })
        {
            requirement.path.push_str("::");
            requirement.path.push_str(req_text);
        }
        for boundary in &module.interfaces.boundary_machines {
            if module.identities.text(boundary.identity) == Some(req_text)
                || (service_id.is_some() && boundary.owning_service == service_id)
            {
                covered_boundaries.push(boundary.id);
            }
        }
        let (method, provider_row) = build_surface_intrinsic_method_and_row(
            ctx,
            plan,
            surface_method,
            &schema_declaration,
            requirement,
            row,
            machine.as_ref(),
            compiler_intrinsic_execution,
            &incomplete,
        )?;
        methods.push(method);
        rows.push(provider_row);
    }
    methods.sort_by(|left, right| left.requirement.cmp(&right.requirement));
    rows.sort_by(|left, right| left.requirement.cmp(&right.requirement));
    Ok((
        PackagePolicyProviderPlan {
            plan_name: plan.name.as_ref().to_owned(),
            realizing_package: None,
            schema_declaration,
            schema_application,
            provider_type: plan.provider_type.as_ref().to_owned(),
            provider_type_declaration: None,
            provider_application: None,
            target: plan.target.as_ref().to_owned(),
            methods,
            rows,
            grants: Vec::new(),
        },
        service_id,
        covered_boundaries,
    ))
}

#[allow(clippy::too_many_arguments)]
fn build_surface_intrinsic_method_and_row(
    ctx: ProviderReviewContext<'_>,
    plan: &ProviderPlan,
    surface_method: &build_providers::plans::ServiceMethod,
    schema_declaration: &PackageReviewNominalIdentity,
    requirement: PackageReviewNominalIdentity,
    row: &build_providers::plans::ProviderPlanRow,
    machine: &str,
    compiler_intrinsic_execution: Option<PackageReviewCompilerIntrinsicExecution>,
    incomplete: &impl Fn() -> Vec<Diagnostic>,
) -> Result<(PackagePolicyServiceMethod, PackagePolicyProviderRow), Vec<Diagnostic>> {
    let parameter_type_identities: Vec<String> = surface_method
        .parameter_type_identities
        .iter()
        .map(|&id| plan.schema.declaration.identities.text(id).to_owned())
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
        plan.schema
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
    let (authority_reach, authority_synchronous_invocations) = project_surface_method_authority(
        ctx.module,
        ctx.reviewed_services,
        surface_method,
        incomplete,
    )?;

    let method = PackagePolicyServiceMethod {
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
        identities: plan.schema.declaration.identities.clone(),
        calling: Vec::new(),
    };
    let provider_row = PackagePolicyProviderRow {
        method: row.method.as_ref().to_owned(),
        requirement,
        requirement_application: None,
        realization: None,
        native_build: None,
        requirement_lifetime_partition: row.requirement_lifetime_partition.clone(),
        admitted_same_stack_bytes: row.admitted_same_stack_bytes,
        binding: PackagePolicyProviderBinding::CompilerIntrinsic {
            machine: machine.to_owned(),
        },
        compiler_intrinsic_execution,
        installation_reach: None,
    };
    Ok((method, provider_row))
}

fn resolve_plan_selection(
    ctx: ProviderReviewContext<'_>,
    plan: &ProviderPlan,
    schema_name: &str,
    explicit_selections: &[&source_compiler::compile_product::SideTableProviderSelection],
    default_selections: &[&source_compiler::compile_product::SideTableProviderSelection],
) -> Result<
    (
        syntax_trees::item::ItemHandle,
        syntax_trees::item::ItemHandle,
        u32,
        u32,
        Option<String>,
    ),
    Vec<Diagnostic>,
> {
    let declarations = ctx.declarations;
    let files = ctx.files;
    let ast = &declarations.syntax.ast;
    let selection_matches_schema =
        |selection: &source_compiler::compile_product::SideTableProviderSelection| {
            if selection.subject.path.as_ref() == schema_name
                || short_name(&selection.subject.path) == short_name(schema_name)
                || selection.subject.application.as_deref() == Some(schema_name)
            {
                return true;
            }
            if !schema_name.starts_with("trait-application(") {
                return false;
            }
            let Some(handle) =
                unique_root_item_for_symbol(declarations, selection.subject.symbol.raw())
            else {
                return false;
            };
            let Item::Trait(trait_def) = ast.root_item(handle) else {
                return false;
            };
            let Some(trait_file) = selected_file_at(files, trait_def.name.source_span()) else {
                return false;
            };
            let Ok(decl) = service_trait_nominal_identity(
                trait_file,
                trait_def.name.as_str(ast),
                ctx.exact_toolchain_sources,
            ) else {
                return false;
            };
            super::native_bindings::canonical_unapplied_trait_key(&decl)
                .is_ok_and(|key| key == schema_name)
        };
    let plan_app = plan.application_identity();
    let matches_plan =
        |selection: &source_compiler::compile_product::SideTableProviderSelection| {
            let provider_name_matches = selection.provider.path.as_ref()
                == plan.provider_type.as_ref()
                || short_name(&selection.provider.path) == short_name(&plan.provider_type);
            let provider_app_matches = if let (Some(expected), Some(actual)) =
                (plan_app, selection.provider.application.as_deref())
            {
                expected == actual
            } else {
                true
            };
            provider_name_matches && provider_app_matches && selection_matches_schema(selection)
        };
    let pick_unique =
        |candidates: &[&source_compiler::compile_product::SideTableProviderSelection]| {
            let mut matched_indices: Vec<usize> = Vec::new();
            for (index, &selection) in candidates.iter().enumerate() {
                if !matches_plan(selection) {
                    continue;
                }
                let duplicate = matched_indices.iter().any(|&existing_index| {
                    let existing = candidates[existing_index];
                    existing.subject.symbol == selection.subject.symbol
                        && existing.subject.application == selection.subject.application
                        && existing.provider.symbol == selection.provider.symbol
                        && existing.provider.application == selection.provider.application
                });
                if !duplicate {
                    matched_indices.push(index);
                }
            }
            matched_indices
        };

    let explicit_matched = pick_unique(explicit_selections);
    let selected = match explicit_matched.as_slice() {
        [only] => Some(explicit_selections[*only]),
        [] => {
            let default_matched = pick_unique(default_selections);
            match default_matched.as_slice() {
                [only] => Some(default_selections[*only]),
                [] => None,
                _ => {
                    return Err(unavailable(format!(
                        "one active provider selection matching `{}` ({schema_name})",
                        plan.provider_type
                    )));
                }
            }
        }
        _ => {
            return Err(unavailable(format!(
                "one active provider selection matching `{}` ({schema_name})",
                plan.provider_type
            )));
        }
    };
    if let Some(selection) = selected {
        let trait_handle =
            unique_root_item_for_symbol(declarations, selection.subject.symbol.raw())
                .ok_or_else(|| unavailable(format!("the boundary trait for `{}`", plan.name)))?;
        let conf_handle =
            unique_root_item_for_symbol(declarations, selection.provider.symbol.raw()).ok_or_else(
                || unavailable(format!("the provider conformance for `{}`", plan.name)),
            )?;
        return Ok((
            trait_handle,
            conf_handle,
            selection.subject.symbol.raw(),
            selection.provider.symbol.raw(),
            selection.provider.application.as_deref().map(str::to_owned),
        ));
    }

    // Fallback for dependency-selected or target-default plans published in
    // `module.interfaces.provider_selections` without a local Build entry.
    resolve_module_selection_handles(ctx, plan, schema_name)
}

fn resolve_module_selection_handles(
    ctx: ProviderReviewContext<'_>,
    plan: &ProviderPlan,
    schema_name: &str,
) -> Result<
    (
        syntax_trees::item::ItemHandle,
        syntax_trees::item::ItemHandle,
        u32,
        u32,
        Option<String>,
    ),
    Vec<Diagnostic>,
> {
    let declarations = ctx.declarations;
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    let module = ctx.module;
    let missing = || {
        unavailable(format!(
            "one active provider selection matching `{}` ({schema_name})",
            plan.provider_type
        ))
    };
    let mut matching_services = ctx.reviewed_services.iter().filter(|service| {
        let surface = surface_service_name_from_reviewed(service);
        surface == schema_name
            || short_name(surface) == short_name(schema_name)
            || short_name(&service.identity.declaration.path) == short_name(schema_name)
    });
    let (Some(service), None) = (matching_services.next(), matching_services.next()) else {
        return Err(missing());
    };
    let subject_raw = declarations
        .service_owners
        .get((service.id.get() - 1) as usize)
        .copied()
        .flatten()
        .ok_or_else(missing)?;
    let trait_handle =
        unique_root_item_for_symbol(declarations, subject_raw).ok_or_else(missing)?;

    let provider_short = short_name(&plan.provider_type);
    let mut matching_confs = declarations
        .named_conformance_items()
        .iter()
        .copied()
        .filter_map(|handle| {
            let Item::Conformance(conformance) = ast.root_item(handle) else {
                return None;
            };
            let alias = conformance.alias.as_ref()?;
            if alias.as_str(ast) != provider_short {
                return None;
            }
            let conf_symbol = syntax.resolved.item_symbol(&syntax.dense_index, handle)?;
            let (resolved_conf, resolved_trait) = syntax
                .resolved
                .static_conformance_argument(conformance.trait_name.source_span())?;
            if resolved_conf != conf_symbol
                || !trait_equals_or_inherits(declarations, resolved_trait.raw(), subject_raw)
            {
                return None;
            }
            let file = selected_file_at(ctx.files, alias.source_span())?;
            if plan.provider_type_package_identity.is_some()
                && file.package_identity != plan.provider_type_package_identity
            {
                return None;
            }
            Some((handle, conf_symbol.raw()))
        });
    let (Some((conf_handle, conf_symbol)), None) = (matching_confs.next(), matching_confs.next())
    else {
        return Err(missing());
    };
    let module_app = module
        .interfaces
        .provider_selections
        .iter()
        .find(|choice| {
            choice.target.as_ref() == plan.target.as_ref()
                && module
                    .identities
                    .text(choice.provider_identity)
                    .is_some_and(|name| name == plan.provider_type.as_ref())
        })
        .and_then(|choice| choice.provider_application)
        .and_then(|id| module.identities.text(id))
        .map(str::to_owned);
    Ok((
        trait_handle,
        conf_handle,
        subject_raw,
        conf_symbol,
        module_app,
    ))
}

fn project_plan_lifetime_header(
    ast: &syntax_trees::SyntaxTrees,
    trait_def: &TraitDefinition,
    conformance_def: &ConformanceItem,
    incomplete: &impl Fn() -> Vec<Diagnostic>,
) -> Result<(u32, u32, Vec<u32>), Vec<Diagnostic>> {
    let schema_lifetime_parameter_count =
        u32::try_from(trait_def.lifetime_parameters.len()).map_err(|_| incomplete())?;
    let application_lifetime_parameter_count =
        u32::try_from(conformance_def.lifetime_parameters.len()).map_err(|_| incomplete())?;
    let schema_lifetime_arguments = if conformance_def.trait_lifetime_arguments.is_empty() {
        (0..schema_lifetime_parameter_count).collect()
    } else {
        if conformance_def.trait_lifetime_arguments.len() != trait_def.lifetime_parameters.len() {
            return Err(incomplete());
        }
        let mut arguments = Vec::with_capacity(conformance_def.trait_lifetime_arguments.len());
        for argument in &conformance_def.trait_lifetime_arguments {
            let arg_name = argument.as_str(ast);
            if let Some(position) = conformance_def
                .lifetime_parameters
                .iter()
                .position(|declared| declared.as_str(ast) == arg_name)
            {
                let ordinal = schema_lifetime_parameter_count
                    .checked_add(u32::try_from(position).map_err(|_| incomplete())?)
                    .ok_or_else(incomplete)?;
                arguments.push(ordinal);
            } else if let Some(position) = trait_def
                .lifetime_parameters
                .iter()
                .position(|declared| declared.as_str(ast) == arg_name)
            {
                arguments.push(u32::try_from(position).map_err(|_| incomplete())?);
            } else {
                return Err(incomplete());
            }
        }
        arguments
    };
    Ok((
        schema_lifetime_parameter_count,
        application_lifetime_parameter_count,
        schema_lifetime_arguments,
    ))
}

fn find_unique_inherited_signature<'a>(
    declarations: &'a PackageDeclarations,
    trait_handle: syntax_trees::item::ItemHandle,
    method_name: &str,
) -> Option<(syntax_trees::item::ItemHandle, &'a StateSignature)> {
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    let mut pending_traits = vec![trait_handle];
    let mut visited_traits = Vec::new();
    let mut matched = Vec::new();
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
            if sig.name.as_str(ast) == method_name {
                matched.push((current_handle, sig));
            }
        }
        for &parent_ref in ast
            .type_references
            .type_reference_handles(current_trait.parents)
        {
            if let Some(parent_symbol) =
                syntax.resolved.type_symbol(&syntax.dense_index, parent_ref)
                && let Some(item_handle) = declarations.unique_item_for_symbol(parent_symbol)
                && !visited_traits.contains(&item_handle)
            {
                pending_traits.push(item_handle);
            }
        }
    }
    match matched.as_slice() {
        [only] => Some(*only),
        _ => None,
    }
}

fn project_provider_static_parameters(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    sig_type_params: &[TypeParameter],
    incomplete: &impl Fn() -> Vec<Diagnostic>,
) -> Result<Vec<PackagePolicyTypeParameter>, Vec<Diagnostic>> {
    let mut static_parameters = Vec::with_capacity(sig_type_params.len());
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
                    kind: PackagePolicyTypeParameterKind::Const(PackageReviewTypeIdentity {
                        canonical,
                    }),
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
    Ok(static_parameters)
}

fn project_surface_method_authority(
    module: &TerminalModule,
    reviewed_services: &[ReviewedService],
    surface_method: &build_providers::plans::ServiceMethod,
    incomplete: &impl Fn() -> Vec<Diagnostic>,
) -> Result<
    (
        Vec<PackageReviewServiceIdentity>,
        Vec<PackageReviewSynchronousInvocation>,
    ),
    Vec<Diagnostic>,
> {
    let mut authority_reach = Vec::new();
    for reach_name in &surface_method.service_reach {
        let service = find_reviewed_service_by_name(module, reviewed_services, reach_name)
            .ok_or_else(incomplete)?;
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
                let service =
                    find_reviewed_service_by_name(module, reviewed_services, name.as_ref())
                        .ok_or_else(incomplete)?;
                authority_synchronous_invocations.push(
                    PackageReviewSynchronousInvocation::Service(service.identity.clone()),
                );
            }
        }
    }
    authority_synchronous_invocations.sort();
    authority_synchronous_invocations.dedup();
    Ok((authority_reach, authority_synchronous_invocations))
}

#[allow(clippy::too_many_arguments)]
fn project_conformance_row_binding(
    ctx: ProviderReviewContext<'_>,
    plan: &ProviderPlan,
    row: &build_providers::plans::ProviderPlanRow,
    row_execution: Option<CompilerIntrinsicExecutionIdentity>,
    realizing_package: Option<PackageKeyIdentity>,
    realization_identity: &PackageReviewNominalIdentity,
    requirement: &PackageReviewNominalIdentity,
    projected_native: &super::native_bindings::ProjectedNativeBindings,
    build_callable_identity: &str,
) -> Result<
    (
        PackagePolicyProviderBinding,
        Option<PackageReviewNominalIdentity>,
        Option<PackagePolicyEvaluatedBindingProducer>,
        Option<PackageReviewCompilerIntrinsicExecution>,
    ),
    Vec<Diagnostic>,
> {
    let incomplete = || {
        unavailable(format!(
            "the binding on row `{}` of provider plan `{}`",
            row.method, plan.name
        ))
    };
    match &row.binding {
        ProviderBinding::CheckedAdapter {
            machine_identity,
            machine_package_identity,
        } => {
            let machine_id_text = plan.identity_text(*machine_identity).to_owned();
            if machine_id_text.is_empty() {
                return Err(incomplete());
            }
            let effective_package = if realizing_package.is_none() {
                None
            } else {
                machine_package_identity.or(realizing_package)
            };
            Ok((
                PackagePolicyProviderBinding::CheckedAdapter {
                    machine_identity: machine_id_text,
                    machine_package_identity: effective_package,
                },
                Some(realization_identity.clone()),
                None,
                None,
            ))
        }
        ProviderBinding::Import { .. } => {
            let (projected_binding, _producer) = super::native_bindings::plan_row_native_binding(
                &row.binding,
                ctx.build_identity,
                build_callable_identity,
                ctx.package,
                ctx.target,
            )?;
            Ok((
                projected_binding,
                Some(realization_identity.clone()),
                None,
                None,
            ))
        }
        ProviderBinding::Syscall { number } => {
            if u32::try_from(*number).is_err() {
                return Err(incomplete());
            }
            let evaluated = if ctx.target.platform_family() == target::TargetPlatformFamily::Linux
                && !build_callable_identity.is_empty()
                && ctx.build_identity.owner == PackageReviewNominalOwner::Package(ctx.package)
            {
                Some(PackagePolicyProviderEvaluatedSyscall {
                    target: ctx.target.identity().as_str().to_owned(),
                    producer: PackagePolicyEvaluatedBindingProducer {
                        declaration: ctx.build_identity.clone(),
                        package: Some(ctx.package),
                        callable_identity: build_callable_identity.to_owned(),
                    },
                })
            } else {
                None
            };
            Ok((
                PackagePolicyProviderBinding::Syscall {
                    number: *number,
                    evaluated,
                },
                Some(realization_identity.clone()),
                None,
                None,
            ))
        }
        ProviderBinding::FunctionField { .. } => {
            let projected_binding = if let Some(matched) = projected_native
                .bindings
                .iter()
                .find(|binding| binding.method.requirement == *requirement)
            {
                matched.binding.clone()
            } else {
                super::native_bindings::plan_row_native_binding(
                    &row.binding,
                    ctx.build_identity,
                    build_callable_identity,
                    ctx.package,
                    ctx.target,
                )?
                .0
            };
            Ok((
                projected_binding,
                Some(realization_identity.clone()),
                None,
                None,
            ))
        }
        ProviderBinding::CompilerIntrinsic { machine } => {
            if machine.is_empty() {
                return Err(incomplete());
            }
            let compiler_intrinsic_execution = row_execution
                .map(project_compiler_intrinsic_execution)
                .transpose()?
                .flatten();
            let row_realization = if realizing_package.is_none() {
                None
            } else {
                Some(realization_identity.clone())
            };
            Ok((
                PackagePolicyProviderBinding::CompilerIntrinsic {
                    machine: machine.as_ref().to_owned(),
                },
                row_realization,
                None,
                compiler_intrinsic_execution,
            ))
        }
    }
}

fn project_active_unmaterialized_local_plans(
    ctx: ProviderReviewContext<'_>,
    checked: &ReviewedProduct,
    explicit_selections: &[&source_compiler::compile_product::SideTableProviderSelection],
    default_selections: &[&source_compiler::compile_product::SideTableProviderSelection],
    plans: &mut Vec<PackagePolicyProviderPlan>,
    covered_services: &mut Vec<ServiceId>,
    covered_boundaries: &mut Vec<BoundaryMachineId>,
) -> Result<(), Vec<Diagnostic>> {
    let declarations = ctx.declarations;
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    let module = ctx.module;
    let target_name = ctx.target.target_name();

    for selection in explicit_selections
        .iter()
        .chain(default_selections.iter())
        .copied()
    {
        let Some(trait_handle) =
            unique_root_item_for_symbol(declarations, selection.subject.symbol.raw())
        else {
            continue;
        };
        let Item::Trait(trait_def) = ast.root_item(trait_handle) else {
            continue;
        };
        if !trait_def.is_boundary || !trait_def.type_parameters.is_empty() {
            continue;
        }
        let Some(conf_handle) =
            unique_root_item_for_symbol(declarations, selection.provider.symbol.raw())
        else {
            continue;
        };
        let Item::Conformance(conformance_def) = ast.root_item(conf_handle) else {
            continue;
        };
        let Some(conf_alias) = conformance_def.alias.as_ref() else {
            continue;
        };
        let Some(conf_file) = selected_file_at(ctx.files, conf_alias.source_span()) else {
            continue;
        };
        if conf_file.package_identity != Some(ctx.package) {
            continue;
        }
        let Some(trait_file) = selected_file_at(ctx.files, trait_def.name.source_span()) else {
            continue;
        };
        let schema_declaration = service_trait_nominal_identity(
            trait_file,
            trait_def.name.as_str(ast),
            ctx.exact_toolchain_sources,
        )?;
        let provider_declaration = declaration_nominal_identity_with_sources(
            conf_file,
            conf_alias.as_str(ast),
            ctx.exact_toolchain_sources,
        )?;
        let already_present = plans.iter().any(|existing| {
            existing.target == target_name
                && existing.schema_declaration == schema_declaration
                && existing.provider_type_declaration.as_ref() == Some(&provider_declaration)
        });
        if already_present {
            continue;
        }
        let matched_service = ctx
            .reviewed_services
            .iter()
            .find(|service| service.identity.declaration == schema_declaration);
        let Some(service) = matched_service else {
            continue;
        };
        let matching_candidates: Vec<_> = module
            .interfaces
            .provider_candidates
            .iter()
            .filter(|candidate| {
                module
                    .boundary_machine(candidate.boundary)
                    .and_then(|header| header.owning_service)
                    == Some(service.id)
                    && module
                        .identities
                        .text(candidate.provider_identity)
                        .is_some_and(|name| short_name(name) == conf_alias.as_str(ast))
            })
            .collect();
        if matching_candidates.is_empty() {
            continue;
        }
        let incomplete = || {
            unavailable(format!(
                "the local target provider plan `{}`",
                provider_declaration.path
            ))
        };
        let Some((resolved_conf_sym, resolved_trait_sym)) = syntax
            .resolved
            .static_conformance_argument(conformance_def.trait_name.source_span())
        else {
            return Err(incomplete());
        };
        if resolved_conf_sym != selection.provider.symbol
            || !trait_equals_or_inherits(
                declarations,
                resolved_trait_sym.raw(),
                selection.subject.symbol.raw(),
            )
        {
            return Err(incomplete());
        }
        let (
            schema_lifetime_parameter_count,
            application_lifetime_parameter_count,
            schema_lifetime_arguments,
        ) = project_plan_lifetime_header(ast, trait_def, conformance_def, &incomplete)?;
        let application_scope = schema_lifetime_parameter_count
            .checked_add(application_lifetime_parameter_count)
            .ok_or_else(incomplete)?;
        let provider_type = module
            .interfaces
            .provider_selections
            .iter()
            .find(|choice| {
                choice.target.as_ref() == target_name
                    && module
                        .identities
                        .text(choice.provider_identity)
                        .is_some_and(|name| short_name(name) == conf_alias.as_str(ast))
            })
            .and_then(|choice| module.identities.text(choice.provider_identity))
            .or_else(|| {
                module
                    .identities
                    .text(matching_candidates[0].provider_identity)
            })
            .unwrap_or(conf_alias.as_str(ast))
            .to_owned();
        let plan_name = format!(
            "local-provider:{target_name}:{}:{}",
            schema_declaration.path, provider_declaration.path
        );
        let mut methods = Vec::new();
        let mut rows = Vec::new();
        for candidate in &matching_candidates {
            let boundary = module
                .boundary_machine(candidate.boundary)
                .ok_or_else(incomplete)?;
            let req_text = module
                .identities
                .text(candidate.source_requirement_identity)
                .ok_or_else(incomplete)?;
            let method_name = short_name(req_text)
                .split(['(', '#'])
                .next()
                .unwrap_or("")
                .to_owned();
            if method_name.is_empty() {
                return Err(incomplete());
            }
            let (declaring_trait_handle, signature) =
                find_unique_inherited_signature(declarations, trait_handle, &method_name)
                    .ok_or_else(incomplete)?;
            let Item::Trait(declaring_trait_def) = ast.root_item(declaring_trait_handle) else {
                return Err(incomplete());
            };
            let declaring_trait_file =
                selected_file_at(ctx.files, declaring_trait_def.name.source_span())
                    .ok_or_else(incomplete)?;
            let requirement_owner = service_trait_nominal_identity(
                declaring_trait_file,
                declaring_trait_def.name.as_str(ast),
                ctx.exact_toolchain_sources,
            )?;
            let mut requirement = requirement_owner.clone();
            requirement.path.push_str("::");
            requirement.path.push_str(&method_name);
            if rows
                .iter()
                .any(|existing: &PackagePolicyProviderRow| existing.requirement == requirement)
            {
                covered_boundaries.push(candidate.boundary);
                continue;
            }
            let sig_type_params = ast.items.type_parameters(signature.type_parameters);
            let static_parameters = project_provider_static_parameters(
                declarations,
                ctx.files,
                sig_type_params,
                &incomplete,
            )?;
            let mut combined_lifetimes = Vec::with_capacity(
                trait_def.lifetime_parameters.len()
                    + conformance_def.lifetime_parameters.len()
                    + signature.lifetime_parameters.len(),
            );
            combined_lifetimes.extend_from_slice(&trait_def.lifetime_parameters);
            combined_lifetimes.extend_from_slice(&conformance_def.lifetime_parameters);
            combined_lifetimes.extend_from_slice(&signature.lifetime_parameters);
            let mut lifetimes = ProviderRegions {
                names: &combined_lifetimes,
                count: combined_lifetimes.len(),
            };
            let declaring_trait_params = ast
                .items
                .type_parameters(declaring_trait_def.type_parameters);
            let source_params = ast.items.state_parameters(signature.parameters);
            let mut parameters = Vec::with_capacity(source_params.len());
            let mut parameter_type_identities = Vec::with_capacity(source_params.len());
            for &param_handle in source_params {
                let param = ast.items.state_parameter(param_handle);
                let canonical = provider_member_type(
                    ProviderMemberTypeContext {
                        declarations,
                        files: ctx.files,
                        trait_params: declaring_trait_params,
                        sig_params: sig_type_params,
                        const_substitutions: &[],
                    },
                    param.type_reference,
                    &mut lifetimes,
                    false,
                    0,
                )?;
                parameters.push(PackageReviewSignatureParameter {
                    name: param.name.as_str(ast).to_owned(),
                    type_identity: PackageReviewTypeIdentity {
                        canonical: canonical.clone(),
                    },
                    is_const: param.is_const,
                    is_mutable: param.is_mutable,
                });
                parameter_type_identities.push(canonical);
            }
            let (result, result_type_identity) = if signature.return_type.is_valid() {
                let canonical = provider_member_type(
                    ProviderMemberTypeContext {
                        declarations,
                        files: ctx.files,
                        trait_params: declaring_trait_params,
                        sig_params: sig_type_params,
                        const_substitutions: &[],
                    },
                    signature.return_type,
                    &mut lifetimes,
                    true,
                    0,
                )?;
                (
                    Some(PackageReviewTypeIdentity {
                        canonical: canonical.clone(),
                    }),
                    Some(canonical),
                )
            } else {
                (None, None)
            };
            let requirement_lifetime_parameter_count = u32::try_from(
                lifetimes
                    .count
                    .checked_sub(application_scope as usize)
                    .ok_or_else(incomplete)?,
            )
            .map_err(|_| incomplete())?;
            let machine_id_text = module
                .identities
                .text(candidate.candidate_identity)
                .filter(|text| !text.is_empty())
                .ok_or_else(incomplete)?
                .to_owned();
            let mut realization = provider_declaration.clone();
            realization.path.push_str("::");
            realization.path.push_str(&method_name);

            let mut authority_reach = Vec::new();
            let mut service_reach_names = Vec::new();
            for &reach_id in &boundary.published_service_ceiling {
                let reviewed = ctx
                    .reviewed_services
                    .iter()
                    .find(|item| item.id == reach_id)
                    .ok_or_else(incomplete)?;
                authority_reach.push(reviewed.identity.clone());
                let raw_name = module
                    .service(reach_id)
                    .and_then(|item| module.identities.text(item.identity))
                    .ok_or_else(incomplete)?;
                service_reach_names.push(raw_name.to_owned());
            }
            authority_reach.sort();
            authority_reach.dedup();
            service_reach_names.sort();
            service_reach_names.dedup();

            let (may_suspend, may_block) =
                boundary
                    .declaration
                    .as_ref()
                    .map_or((false, false), |decl| {
                        (
                            decl.source.published_may_suspend,
                            decl.source.published_may_block,
                        )
                    });
            methods.push(PackagePolicyServiceMethod {
                completion: boundary.completion,
                name: method_name.clone(),
                requirement_owner,
                requirement: requirement.clone(),
                signature: PackagePolicyServiceSignature {
                    schema_arguments: Vec::new(),
                    schema_lifetime_parameter_count,
                    schema_lifetime_arguments: schema_lifetime_arguments.clone(),
                    application_lifetime_parameter_count,
                    requirement_arguments: Vec::new(),
                    requirement_lifetime_arguments: Vec::new(),
                    requirement_lifetime_parameter_count,
                    static_parameters,
                    parameters,
                    result,
                },
                authority: PackagePolicyServiceAuthority {
                    service_reach: authority_reach,
                    synchronous_invocations: Vec::new(),
                    progress_premises: Vec::new(),
                },
                parameter_count: parameter_type_identities.len(),
                parameter_type_identities,
                entry_claims: Vec::new(),
                has_result: result_type_identity.is_some(),
                result_type_identity,
                domain_memberships: Vec::new(),
                result_claims: Vec::new(),
                service_reach: service_reach_names,
                synchronous_invocations: Vec::new(),
                may_suspend,
                may_block,
                admitted_same_stack_bytes: signature.admitted_same_stack_bytes,
                terminates_guarantee: boundary.unconditional_termination,
                termination_premises: Vec::new(),
                identities: Default::default(),
                calling: Vec::new(),
            });
            rows.push(PackagePolicyProviderRow {
                method: method_name,
                requirement,
                requirement_application: None,
                realization: Some(realization),
                native_build: None,
                requirement_lifetime_partition: Vec::new(),
                admitted_same_stack_bytes: signature.admitted_same_stack_bytes,
                binding: PackagePolicyProviderBinding::CheckedAdapter {
                    machine_identity: machine_id_text,
                    machine_package_identity: Some(ctx.package),
                },
                compiler_intrinsic_execution: None,
                installation_reach: None,
            });
            covered_boundaries.push(candidate.boundary);
        }
        if methods.is_empty() {
            continue;
        }
        methods.sort_by(|left, right| left.requirement.cmp(&right.requirement));
        rows.sort_by(|left, right| left.requirement.cmp(&right.requirement));
        covered_services.push(service.id);
        plans.push(PackagePolicyProviderPlan {
            plan_name,
            realizing_package: Some(ctx.package),
            schema_declaration,
            schema_application: service.identity.application.clone(),
            provider_type,
            provider_type_declaration: Some(provider_declaration),
            provider_application: None,
            target: target_name.to_owned(),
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
    Ok(())
}

/// Project every reviewed target numeric binding (`ReviewedNumericBinding`) into
/// canonical v82 `PackagePolicyProviderPlan` rows. Fails closed if any leaf
/// cannot be mapped to a verified intrinsic execution or checked float adapter.
pub(in crate::planning::package_review) fn project_numeric_bindings(
    ctx: ProviderReviewContext<'_>,
    providers: &compiler::ReviewedPackageProviders,
) -> Result<(Vec<PackagePolicyProviderPlan>, Vec<BoundaryMachineId>), Vec<Diagnostic>> {
    let review = providers
        .providers
        .package_review()
        .ok_or_else(|| unavailable("the checked target review inventories"))?;
    let numeric = review.numeric.as_ref().map_err(Clone::clone)?;
    if numeric.is_empty() {
        return Ok((Vec::new(), Vec::new()));
    }
    let mut plans = Vec::with_capacity(numeric.len());
    let mut covered_boundaries = Vec::with_capacity(numeric.len());
    for entry in numeric {
        let plan = project_numeric_leaf(ctx, entry.boundary(), entry.leaf())?;
        plans.push(plan);
        covered_boundaries.push(entry.boundary());
    }
    plans.sort_by(PackagePolicyProviderPlan::compare_canonical);
    if plans
        .windows(2)
        .any(|pair| pair[0].compare_canonical(&pair[1]).is_eq())
    {
        return Err(unavailable("unique target numeric binding plans"));
    }
    covered_boundaries.sort_unstable();
    covered_boundaries.dedup();
    Ok((plans, covered_boundaries))
}

/// Project one verified `(BoundaryMachineId, DirectBoundaryLeaf)` numeric
/// target binding into a canonical v82 `PackagePolicyProviderPlan`.
pub(super) fn project_numeric_leaf(
    ctx: ProviderReviewContext<'_>,
    boundary_id: BoundaryMachineId,
    leaf: &DirectBoundaryLeaf,
) -> Result<PackagePolicyProviderPlan, Vec<Diagnostic>> {
    let incomplete = || {
        unavailable(format!(
            "the target numeric binding `{}`",
            leaf.callable_identity
        ))
    };
    let module = ctx.module;
    let plan = &leaf.plan;
    if plan.target.as_ref() != ctx.target.target_name() || plan.name.is_empty() {
        return Err(incomplete());
    }
    let ([row], [surface_method]) = (
        plan.rows.as_slice(),
        plan.schema.declaration.methods.as_slice(),
    ) else {
        return Err(incomplete());
    };
    if !surface_method.termination_premises.is_empty() {
        return Err(unavailable("numeric binding progress premises"));
    }
    let boundary = module
        .boundary_machine(boundary_id)
        .ok_or_else(incomplete)?;
    let meaning = boundary.numeric_intrinsic.ok_or_else(incomplete)?;
    let float_decl =
        terminal_semantics::numeric_primitives::float_declaration(meaning).map_err(unavailable)?;
    let schema_declaration =
        resolve_numeric_schema_declaration(ctx, boundary, float_decl.owner_name)
            .ok_or_else(incomplete)?;
    let mut requirement = schema_declaration.clone();
    requirement.path.push_str("::");
    requirement.path.push_str(row.method.as_ref());

    let (
        realizing_package,
        provider_type_declaration,
        row_realization,
        projected_binding,
        compiler_intrinsic_execution,
    ) = match (&leaf.execution, &row.binding) {
        (
            DirectBoundaryExecution::Intrinsic(Some(execution)),
            ProviderBinding::CompilerIntrinsic { machine },
        ) => {
            if machine.is_empty() {
                return Err(incomplete());
            }
            let expected_exec = CompilerIntrinsicExecutionIdentity::from(meaning);
            if *execution != expected_exec {
                return Err(incomplete());
            }
            let review_exec =
                project_compiler_intrinsic_execution(*execution)?.ok_or_else(incomplete)?;
            (
                None,
                None,
                None,
                PackagePolicyProviderBinding::CompilerIntrinsic {
                    machine: machine.as_ref().to_owned(),
                },
                Some(review_exec),
            )
        }
        (
            DirectBoundaryExecution::CheckedMachine {
                provider_declaration,
                machine_identity,
                ..
            },
            ProviderBinding::CheckedAdapter {
                machine_identity: row_machine,
                machine_package_identity,
            },
        ) => {
            let row_machine_text = plan.identity_text(*row_machine);
            if row_machine_text.is_empty() || row_machine_text != machine_identity.as_ref() {
                return Err(incomplete());
            }
            let provider_decl =
                parse_exact_nominal_identity(provider_declaration).ok_or_else(incomplete)?;
            let owner_matches = match (provider_decl.owner, *machine_package_identity) {
                (PackageReviewNominalOwner::Package(actual), Some(expected)) => actual == expected,
                (PackageReviewNominalOwner::ToolchainSource(_), None) => true,
                _ => false,
            };
            if !owner_matches {
                return Err(incomplete());
            }
            let realization = PackageReviewNominalIdentity {
                owner: provider_decl.owner,
                path: machine_identity.as_ref().to_owned(),
            };
            (
                *machine_package_identity,
                Some(provider_decl),
                Some(realization),
                PackagePolicyProviderBinding::CheckedAdapter {
                    machine_identity: machine_identity.as_ref().to_owned(),
                    machine_package_identity: *machine_package_identity,
                },
                None,
            )
        }
        (DirectBoundaryExecution::Intrinsic(None), _)
        | (DirectBoundaryExecution::Foreign(_), _)
        | (DirectBoundaryExecution::Intrinsic(Some(_)), _)
        | (DirectBoundaryExecution::CheckedMachine { .. }, _) => {
            return Err(incomplete());
        }
    };

    let (method, mut provider_row) = build_surface_intrinsic_method_and_row(
        ctx,
        plan,
        surface_method,
        &schema_declaration,
        requirement,
        row,
        "",
        compiler_intrinsic_execution,
        &incomplete,
    )?;
    provider_row.realization = row_realization;
    provider_row.binding = projected_binding;

    Ok(PackagePolicyProviderPlan {
        plan_name: plan.name.as_ref().to_owned(),
        realizing_package,
        schema_declaration,
        schema_application: None,
        provider_type: plan.provider_type.as_ref().to_owned(),
        provider_type_declaration,
        provider_application: None,
        target: plan.target.as_ref().to_owned(),
        methods: vec![method],
        rows: vec![provider_row],
        grants: Vec::new(),
    })
}

fn resolve_numeric_schema_declaration(
    ctx: ProviderReviewContext<'_>,
    boundary: &terminal_psi::BoundaryMachineDeclaration,
    owner_name: &str,
) -> Option<PackageReviewNominalIdentity> {
    if let Some(owner_text) = ctx.module.identities.text(boundary.owner.identity())
        && let Some(parsed) = parse_exact_nominal_identity(owner_text)
    {
        return Some(parsed);
    }
    for file in ctx.files.selected_files() {
        if !file.origin.is_toolchain() {
            continue;
        }
        let Ok(logical) = file.logical_filename() else {
            continue;
        };
        if !logical.contains("numeric") {
            continue;
        }
        if let Ok(identity) =
            declaration_nominal_identity_with_sources(file, owner_name, ctx.exact_toolchain_sources)
        {
            return Some(identity);
        }
    }
    if let Some(&(_, digest)) = ctx.exact_toolchain_sources.first() {
        return Some(PackageReviewNominalIdentity {
            owner: PackageReviewNominalOwner::ToolchainSource(
                PackageReviewToolchainSourceIdentity { digest },
            ),
            path: format!("core/numeric::{owner_name}"),
        });
    }
    None
}

pub(super) struct ProviderRegions<'a> {
    pub(super) names: &'a [syntax_trees::identifier::Identifier],
    pub(super) count: usize,
}

#[derive(Clone, Copy)]
pub(super) struct ProviderMemberTypeContext<'a> {
    pub(super) declarations: &'a PackageDeclarations,
    pub(super) files: &'a SourceMap,
    pub(super) trait_params: &'a [TypeParameter],
    pub(super) sig_params: &'a [TypeParameter],
    pub(super) const_substitutions: &'a [(&'a str, &'a str)],
}

pub(super) fn provider_member_type(
    context: ProviderMemberTypeContext<'_>,
    reference: TypeReferenceHandle,
    regions: &mut ProviderRegions<'_>,
    result: bool,
    depth: usize,
) -> Result<String, Vec<Diagnostic>> {
    if depth > 64 {
        return Err(unavailable("a bounded provider requirement type"));
    }
    let syntax = &context.declarations.syntax.ast;
    let is_param = |name: &str| {
        context
            .trait_params
            .iter()
            .chain(context.sig_params.iter())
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
                    provider_member_type(context, *referee, regions, result, depth + 1)?,
                    schema_region(ordinal),
                ],
            ))
        }
        TypeReferenceNode::Slice { element_type } => Ok(compound(
            TypeForm::Slice,
            [provider_member_type(
                context,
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
                provider_member_type(context, *element_type, regions, result, depth + 1)?,
                atom(ArrayLengthForm::Literal, &length.to_string()),
            ],
        )),
        TypeReferenceNode::FixedArray {
            element_type,
            length: syntax_trees::types::FixedArrayLength::ConstParameter(name),
        } if is_param(name.as_str(syntax)) => {
            let length_atom = if let Some(&(_, digits)) = context
                .const_substitutions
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
                    provider_member_type(context, *element_type, regions, result, depth + 1)?,
                    length_atom,
                ],
            ))
        }
        TypeReferenceNode::Constrained { base_type, .. }
            if !context.sig_params.is_empty()
                || context
                    .declarations
                    .syntax
                    .type_reference_type(reference)
                    .is_none() =>
        {
            provider_member_type(context, *base_type, regions, result, depth + 1)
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
        | TypeReferenceNode::Unit => {
            callables::declared_type(context.declarations, context.files, reference, None)
        }
    }
}

#[cfg(test)]
mod numeric_and_intrinsic_projection_tests {
    use super::*;
    use crate::planning::package_review::policy;
    use build_providers::plans::{ProviderPlanRow, ServiceMethod, ServiceSchema, ServiceSurface};
    use numeric_literals::FloatFormat;
    use numerics::arithmetic::ArithmeticDomain;
    use numerics::integer_carrier::FixedInteger;
    use numerics::intrinsics::{
        NumericIntrinsic, NumericType, PrimitiveFloatBinaryOperation,
        PrimitiveIntegerComparisonOperation,
    };
    use semantic_vocabulary::{
        BoundaryCompletion, BoundaryRequirementKind, IntegerSign, IntegerType, ScalarType,
    };
    use source_admission::{SourceOrigin, SourceResolutionStratum};
    use terminal_psi::{
        BoundaryDeclarationRole, BoundaryMachineDeclaration, BoundaryMachineResult,
        CheckedBoundaryCallable, CheckedBoundaryExecution, CheckedMachineDeclaration,
        NominalDeclarationIdentity, TerminalIdentityTableBuilder,
    };

    fn make_numeric_leaf(
        meaning: NumericIntrinsic,
        method_name: &str,
        param_types: &[&str],
        result_type: &str,
        target: TargetProfile,
        execution: DirectBoundaryExecution,
    ) -> (TerminalModule, DirectBoundaryLeaf) {
        let mut identities = TerminalIdentityTableBuilder::default();
        let owner_text = format!(
            "nominal(toolchain-source-owner(32:{}),path(core/numeric/float.omg::Float))",
            "22".repeat(32)
        );
        let owner_id = identities.intern(&owner_text);
        let callable_text = format!("Float::{method_name}");
        let callable_id = identities.intern(&callable_text);
        let sem_id = identities.intern(&format!("toolchain::{callable_text}"));
        let state_id = identities.intern(&callable_text);
        let param_ids = param_types
            .iter()
            .map(|ty| identities.intern(ty))
            .collect::<Vec<_>>();
        let result_id = identities.intern(result_type);

        let mut module = TerminalModule::declarations();
        module.identities = identities.build();
        module
            .interfaces
            .boundary_machines
            .push(BoundaryMachineDeclaration {
                id: BoundaryMachineId::new(1).unwrap(),
                identity: callable_id,
                owner: NominalDeclarationIdentity::new(owner_id),
                declaration: Some(CheckedBoundaryCallable {
                    source: CheckedMachineDeclaration {
                        crypto_round: None,
                        machine: NominalDeclarationIdentity::new(owner_id),
                        state: NominalDeclarationIdentity::new(state_id),
                        semantic_declaration: sem_id,
                        parameter_types: param_ids,
                        callable: callable_id,
                        result_type: result_id,
                        contract: [3; 32],
                        published_may_suspend: false,
                        published_may_block: false,
                        specialization: None,
                    },
                    execution: CheckedBoundaryExecution::NumericPrimitive,
                    method_arguments: Vec::new(),
                    service_declaration: [0; 32],
                    operational_dependencies: None,
                }),
                numeric_intrinsic: Some(meaning),
                role: BoundaryDeclarationRole::Callable,
                kind: BoundaryRequirementKind::Machine,
                completion: BoundaryCompletion::NormalReturn,
                unconditional_termination: true,
                attachment: None,
                owning_service: None,
                fixed_service_reach: Vec::new(),
                service_reach_is_installation_bound: false,
                published_service_ceiling: Vec::new(),
                published_synchronous_entries: Vec::new(),
                parameter_order: Vec::new(),
                scalar_parameters: Vec::new(),
                scalar_secret_parameters: Vec::new(),
                structural_parameters: Vec::new(),
                requires: Vec::new(),
                normal_qualifications: Vec::new(),
                scalar_domain_requirements: Vec::new(),
                membership_requires: Vec::new(),
                membership_ensures: Vec::new(),
                result: BoundaryMachineResult::Scalar(
                    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap())
                        .into(),
                ),
                result_lifetimes: None,
                scalar_requires: Vec::new(),
                scalar_ensures: Vec::new(),
                crash_routes: Vec::new(),
                reference_outputs: Vec::new(),
                program_local_root_introductions: Vec::new(),
                content_guarantees: Vec::new(),
            });

        let mut surface = ServiceSurface::default();
        surface.trait_name = surface.identities.intern(&callable_text);
        let req_id = surface.identities.intern(&callable_text);
        let surface_params = param_types
            .iter()
            .map(|ty| surface.identities.intern(ty))
            .collect::<Vec<_>>();
        let surface_result = surface.identities.intern(result_type);
        surface.methods.push(ServiceMethod {
            completion: BoundaryCompletion::NormalReturn,
            name: method_name.into(),
            requirement_owner: "Float".into(),
            requirement_identity: req_id,
            parameter_count: param_types.len(),
            parameter_type_identities: surface_params,
            has_result: true,
            result_type_identity: surface_result,
            terminates_guarantee: true,
            ..Default::default()
        });
        let schema = ServiceSchema::from_declaration(std::sync::Arc::new(surface));
        let mut plan = ProviderPlan {
            name: format!("direct-boundary:{}:{callable_text}", target.target_name()).into(),
            provider_type: "Float".into(),
            target: target.target_name().into(),
            schema: schema.clone(),
            ..Default::default()
        };
        let row_req = plan.identities.intern(&callable_text);
        plan.rows.push(ProviderPlanRow {
            method: method_name.into(),
            requirement_identity: row_req,
            declared_requirement_identity: row_req,
            calling_signature: None,
            requirement_lifetime_partition: Vec::new(),
            admitted_same_stack_bytes: 0,
            binding: ProviderBinding::CompilerIntrinsic {
                machine: callable_text.clone().into(),
            },
        });
        let leaf = DirectBoundaryLeaf {
            declaration_identity: std::sync::Arc::from(format!("toolchain::{callable_text}")),
            callable_identity: std::sync::Arc::from(callable_text),
            satisfied_schema: schema,
            plan,
            satisfied_requirement_identity: std::sync::Arc::from(format!("Float::{method_name}")),
            target_realization: None,
            execution,
        };
        (module, leaf)
    }

    #[test]
    fn numeric_intrinsic_leaves_project_all_canonical_execution_kinds_and_fail_closed_on_invalid() {
        let package = PackageKeyIdentity::from_digest([0x66; 32]).unwrap();
        let target = TargetProfile::LinuxX64;
        let mut sources = SourceMap::default();
        let _ = sources.add_checked_instance(
            "pkg/main.omg".into(),
            "public machine anchor() {}",
            "pkg".into(),
            Some(package),
            SourceOrigin::User,
            SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        );
        let declarations = PackageDeclarations::from_test_source_map(&sources, Vec::new());
        let build_identity = PackageReviewNominalIdentity {
            owner: PackageReviewNominalOwner::Package(package),
            path: "build.omg::build".into(),
        };

        let cases = [
            (
                NumericIntrinsic::FloatBinary {
                    operation: PrimitiveFloatBinaryOperation::Add,
                    format: FloatFormat::F64,
                },
                "add",
                &["f64", "f64"][..],
                "f64",
                PackageReviewCompilerIntrinsicExecution::PrimitiveFloatBinary {
                    operation: PrimitiveFloatBinaryOperation::Add,
                    format: FloatFormat::F64,
                },
            ),
            (
                NumericIntrinsic::Negation(FloatFormat::F32),
                "negate",
                &["f32"][..],
                "f32",
                PackageReviewCompilerIntrinsicExecution::NamedFloatNegation(FloatFormat::F32),
            ),
            (
                NumericIntrinsic::Conversion {
                    source: NumericType::F64,
                    target: NumericType::Integer(FixedInteger::signed(32)),
                    domain: ArithmeticDomain::Saturating,
                },
                "from_f64",
                &["f64"][..],
                "i32",
                PackageReviewCompilerIntrinsicExecution::NamedFloatConversion {
                    source: NumericType::F64,
                    target: NumericType::Integer(FixedInteger::signed(32)),
                    domain: ArithmeticDomain::Saturating,
                },
            ),
        ];

        let mut projected_plans = Vec::new();
        for (meaning, method_name, params, res, expected_exec) in cases {
            let execution = DirectBoundaryExecution::Intrinsic(Some(
                CompilerIntrinsicExecutionIdentity::from(meaning),
            ));
            let (module, leaf) =
                make_numeric_leaf(meaning, method_name, params, res, target, execution);
            let ctx = ProviderReviewContext {
                declarations: &declarations,
                files: &sources,
                module: &module,
                reviewed_services: &[],
                build_identity: &build_identity,
                exact_toolchain_sources: &[],
                package,
                target,
            };
            let plan = project_numeric_leaf(ctx, BoundaryMachineId::new(1).unwrap(), &leaf)
                .expect("numeric leaf must project");
            assert_eq!(plan.rows.len(), 1);
            assert_eq!(
                plan.rows[0].compiler_intrinsic_execution,
                Some(expected_exec)
            );
            assert!(matches!(
                plan.rows[0].binding,
                PackagePolicyProviderBinding::CompilerIntrinsic { .. }
            ));
            projected_plans.push(plan);
        }
        projected_plans.sort_by(PackagePolicyProviderPlan::compare_canonical);
        let baseline = PackagePolicyBaseline {
            schema_version: review_evidence::encoding::PACKAGE_POLICY_BASELINE_VERSION,
            package,
            target,
            public_api: PackagePolicyPublicApi {
                traits: Vec::new(),
                conformances: Vec::new(),
                propositions: Vec::new(),
                consts: Vec::new(),
                data: Vec::new(),
                type_aliases: Vec::new(),
                mathematical_definitions: Vec::new(),
                domains: Vec::new(),
                operators: Vec::new(),
            },
            callables: PackagePolicyCallables {
                package,
                target,
                callables: Vec::new(),
            },
            selected_providers: PackagePolicySelectedProviders {
                package,
                target,
                plans: projected_plans,
                families: Vec::new(),
                boundary_grants: Vec::new(),
                exports: Vec::new(),
            },
            terminal_permissions: PackagePolicyTerminalPermissions {
                package,
                target,
                services: Vec::new(),
            },
            representation: PackagePolicyRepresentation {
                package,
                target: policy::representation_target(target).unwrap(),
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
        };
        assert_eq!(baseline.validate_canonical_structure(), Ok(()));

        // PrimitiveIntegerComparison also maps cleanly via `project_compiler_intrinsic_execution`.
        assert_eq!(
            project_compiler_intrinsic_execution(
                CompilerIntrinsicExecutionIdentity::PrimitiveIntegerComparison {
                    operation: PrimitiveIntegerComparisonOperation::Less,
                    integer_type: NumericType::Integer(FixedInteger::U64),
                }
            ),
            Ok(Some(
                PackageReviewCompilerIntrinsicExecution::PrimitiveIntegerComparison {
                    operation: PrimitiveIntegerComparisonOperation::Less,
                    integer_type: NumericType::Integer(FixedInteger::U64),
                }
            ))
        );

        // Negative twin: unmapped `DirectBoundaryExecution::Intrinsic(None)` fails closed.
        let (module, missing_exec_leaf) = make_numeric_leaf(
            NumericIntrinsic::Negation(FloatFormat::F64),
            "negate",
            &["f64"],
            "f64",
            target,
            DirectBoundaryExecution::Intrinsic(None),
        );
        let ctx = ProviderReviewContext {
            declarations: &declarations,
            files: &sources,
            module: &module,
            reviewed_services: &[],
            build_identity: &build_identity,
            exact_toolchain_sources: &[],
            package,
            target,
        };
        assert!(
            project_numeric_leaf(ctx, BoundaryMachineId::new(1).unwrap(), &missing_exec_leaf)
                .is_err()
        );

        // Negative twin: mismatched intrinsic execution meaning fails closed.
        let (module, wrong_exec_leaf) = make_numeric_leaf(
            NumericIntrinsic::Negation(FloatFormat::F64),
            "negate",
            &["f64"],
            "f64",
            target,
            DirectBoundaryExecution::Intrinsic(Some(
                CompilerIntrinsicExecutionIdentity::NamedFloatNegation(FloatFormat::F32),
            )),
        );
        let ctx = ProviderReviewContext {
            declarations: &declarations,
            files: &sources,
            module: &module,
            reviewed_services: &[],
            build_identity: &build_identity,
            exact_toolchain_sources: &[],
            package,
            target,
        };
        assert!(
            project_numeric_leaf(ctx, BoundaryMachineId::new(1).unwrap(), &wrong_exec_leaf)
                .is_err()
        );
    }
}
