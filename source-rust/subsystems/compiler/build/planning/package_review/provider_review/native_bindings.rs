// Projects evaluated target native bindings (`DllImport`, `Syscall`, `FunctionField`)
// and their validated physical calling applications into canonical
// `PackagePolicyNativeBinding` records and opaque `PackagePolicyRepresentationDemand`
// rows, failing closed if any binding, calling plan, opaque use, or producer custody
// cannot be verified against the accepted AST and Terminal Psi declarations.

use super::{
    super::{
        callables,
        declarations::{nominal_identity_from_parts, unavailable},
        services::ReviewedService,
    },
    calling,
};
use build_model::receipts::NativeBindingMaterialization;
use build_providers::plans::{EvaluatedForeignImport, EvaluatedNativeBinding, ProviderBinding};
use calling_conventions::{
    BoundaryCallingApplication, BoundaryNativeParameterOrigin, BoundaryNativeParameterShape,
    BoundaryOpaqueRepresentationMovementRole,
};
use diagnostics::Diagnostic;
use review_evidence::record::*;
use semantic_vocabulary::{BoundaryMachineId, PackageKeyIdentity};
use source_compiler::{
    compile_product::PackageDeclarations, representations::source_inputs::SourceMap,
};
use syntax_trees::{
    item::{Item, StateSignature, TraitDefinition, TypeParameterKind},
    types::{TypeReferenceHandle, TypeReferenceNode},
};
use target::{ForeignLocatorCandidate, NormalizedForeignLocator, TargetProfile};
use terminal_psi::TerminalModule;

pub(in crate::planning::package_review) struct ProjectedNativeBindings {
    pub bindings: Vec<PackagePolicyNativeBinding>,
    pub representation_demands: Vec<PackagePolicyRepresentationDemand>,
    pub covered_boundaries: Vec<BoundaryMachineId>,
    pub callback_slots: Vec<(BoundaryMachineId, u32, String)>,
    pub covered_unused_generic_count: usize,
}

/// Convert a normalized target foreign locator into its canonical review record.
pub(super) fn foreign_locator(locator: &NormalizedForeignLocator) -> PackageReviewForeignLocator {
    match locator.locator() {
        ForeignLocatorCandidate::PeByName { library, export } => {
            PackageReviewForeignLocator::PeByName {
                library: library.clone(),
                export: export.clone(),
            }
        }
        ForeignLocatorCandidate::PeByOrdinal { library, ordinal } => {
            PackageReviewForeignLocator::PeByOrdinal {
                library: library.clone(),
                ordinal: *ordinal,
            }
        }
        ForeignLocatorCandidate::ElfVersioned {
            object,
            symbol,
            version,
        } => PackageReviewForeignLocator::ElfVersioned {
            object: object.clone(),
            symbol: symbol.clone(),
            version: version.clone(),
        },
        ForeignLocatorCandidate::MachODylibSymbol {
            install_name,
            symbol,
        } => PackageReviewForeignLocator::MachODylibSymbol {
            install_name: install_name.clone(),
            symbol: symbol.clone(),
        },
        ForeignLocatorCandidate::WasmImport { module, name } => {
            PackageReviewForeignLocator::WasmImport {
                module: module.clone(),
                name: name.clone(),
            }
        }
    }
}

/// Project an evaluated native binding into a canonical `PackagePolicyProviderBinding`
/// along with its verified Build producer custody.
pub(super) fn evaluated_provider_binding(
    binding: &EvaluatedNativeBinding,
    producer: PackagePolicyEvaluatedBindingProducer,
    target: TargetProfile,
) -> Result<PackagePolicyProviderBinding, Vec<Diagnostic>> {
    let target_identity = target.identity().as_str().to_owned();
    match binding {
        EvaluatedNativeBinding::Import(import) => Ok(PackagePolicyProviderBinding::Import {
            target: target_identity,
            producer,
            locator: foreign_locator(import.locator()),
        }),
        EvaluatedNativeBinding::Syscall(syscall) => Ok(PackagePolicyProviderBinding::Syscall {
            number: syscall.number(),
            evaluated: Some(PackagePolicyProviderEvaluatedSyscall {
                target: target_identity,
                producer,
            }),
        }),
        EvaluatedNativeBinding::FunctionField(field) => {
            Ok(PackagePolicyProviderBinding::FunctionField {
                target: target_identity,
                selector: Box::new(field.selector().clone()),
                producer,
            })
        }
    }
}

/// Project a `ProviderBinding` from a native Build `ProviderPlan` row.
pub(super) fn plan_row_native_binding(
    binding: &ProviderBinding,
    build_identity: &PackageReviewNominalIdentity,
    producer_callable_identity: &str,
    package: PackageKeyIdentity,
    target: TargetProfile,
) -> Result<
    (
        PackagePolicyProviderBinding,
        PackagePolicyEvaluatedBindingProducer,
    ),
    Vec<Diagnostic>,
> {
    if producer_callable_identity.is_empty()
        || build_identity.owner != PackageReviewNominalOwner::Package(package)
    {
        return Err(unavailable("the native binding's evaluated Build producer"));
    }
    let producer = PackagePolicyEvaluatedBindingProducer {
        declaration: build_identity.clone(),
        package: Some(package),
        callable_identity: producer_callable_identity.to_owned(),
    };
    let target_identity = target.identity().as_str().to_owned();
    let projected = match binding {
        ProviderBinding::Import { evaluated } => PackagePolicyProviderBinding::Import {
            target: target_identity,
            producer: producer.clone(),
            locator: foreign_locator(evaluated.locator()),
        },
        ProviderBinding::Syscall { number } => PackagePolicyProviderBinding::Syscall {
            number: *number,
            evaluated: Some(PackagePolicyProviderEvaluatedSyscall {
                target: target_identity,
                producer: producer.clone(),
            }),
        },
        ProviderBinding::FunctionField { evaluated } => {
            PackagePolicyProviderBinding::FunctionField {
                target: target_identity,
                selector: Box::new(evaluated.selector().clone()),
                producer: producer.clone(),
            }
        }
        ProviderBinding::CompilerIntrinsic { .. } | ProviderBinding::CheckedAdapter { .. } => {
            return Err(unavailable("a native binding mechanism on provider plan"));
        }
    };
    Ok((projected, producer))
}

fn producer_from_materialization(
    materialization: &NativeBindingMaterialization,
    build_identity: &PackageReviewNominalIdentity,
    package: PackageKeyIdentity,
) -> Result<PackagePolicyEvaluatedBindingProducer, Vec<Diagnostic>> {
    if materialization.supplier_package != package
        || materialization.producer_identity.is_empty()
        || build_identity.owner != PackageReviewNominalOwner::Package(package)
    {
        return Err(unavailable("the native binding's evaluated Build producer"));
    }
    Ok(PackagePolicyEvaluatedBindingProducer {
        declaration: build_identity.clone(),
        package: Some(package),
        callable_identity: materialization.producer_identity.clone(),
    })
}

/// Project all reviewed target native bindings and their calling applications into
/// canonical `PackagePolicyNativeBinding` and `PackagePolicyRepresentationDemand` rows.
#[allow(clippy::too_many_arguments)]
pub(in crate::planning::package_review) fn project(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    module: &TerminalModule,
    reviewed_services: &[ReviewedService],
    selected_representations: &[PackagePolicyRepresentationSelection],
    providers: &compiler::ReviewedPackageProviders,
    build_identity: &PackageReviewNominalIdentity,
    exact_toolchain_sources: &[(source_text::SourceId, [u8; 32])],
    package: PackageKeyIdentity,
    target: TargetProfile,
) -> Result<ProjectedNativeBindings, Vec<Diagnostic>> {
    let review = providers
        .providers
        .package_review()
        .ok_or_else(|| unavailable("the checked target review inventories"))?;
    let reviewed_bindings = review.bindings.as_ref().map_err(Clone::clone)?;
    let calling_applications = reviewed_bindings.calling.as_ref().map_err(Clone::clone)?;
    if reviewed_bindings.rows.is_empty() && reviewed_bindings.unused_generic_imports.is_empty() {
        return Ok(ProjectedNativeBindings {
            bindings: Vec::new(),
            representation_demands: Vec::new(),
            covered_boundaries: Vec::new(),
            callback_slots: Vec::new(),
            covered_unused_generic_count: 0,
        });
    }

    let representation_target = super::super::policy::representation_target(target)?;
    let mut projected_bindings = Vec::with_capacity(reviewed_bindings.rows.len());
    let mut representation_demands = Vec::new();
    let mut covered_boundaries = Vec::with_capacity(reviewed_bindings.rows.len());
    let mut callback_slots = Vec::new();
    let mut matched_calling = vec![false; calling_applications.len()];

    for row in &reviewed_bindings.rows {
        let incomplete = || {
            unavailable(format!(
                "the complete target native binding `{}`",
                row.materialization.requirement_identity
            ))
        };
        if row.materialization.target != target.target_name() {
            return Err(incomplete());
        }
        let boundary_row = module
            .boundary_machine(row.boundary)
            .ok_or_else(incomplete)?;
        let boundary_decl = boundary_row.declaration.as_ref().ok_or_else(incomplete)?;
        let callable_identity = module
            .identities
            .text(boundary_decl.source.callable)
            .ok_or_else(incomplete)?;
        let service_id = boundary_row.owning_service.ok_or_else(incomplete)?;
        let reviewed_service = reviewed_services
            .iter()
            .find(|service| service.id == service_id)
            .ok_or_else(|| unavailable("a checked service declaration"))?;
        let (trait_def, signature, schema_declaration) = resolve_boundary_requirement(
            declarations,
            files,
            service_id,
            &row.materialization.requirement_identity,
            boundary_row,
            module,
            exact_toolchain_sources,
        )?;
        if schema_declaration != reviewed_service.identity.declaration {
            return Err(incomplete());
        }
        let method_name = signature.name.as_str(&declarations.syntax.ast).to_owned();
        let mut requirement_identity = schema_declaration.clone();
        requirement_identity.path.push_str("::");
        requirement_identity.path.push_str(&method_name);

        let boundary_abi = module.calling_abi_identity(row.boundary).map_err(|_| {
            unavailable(format!(
                "one validated calling plan for `{callable_identity}`"
            ))
        })?;
        let calling_matches: Vec<usize> = calling_applications
            .iter()
            .enumerate()
            .filter_map(|(index, app)| (app.abi == boundary_abi).then_some(index))
            .collect();
        let [calling_index] = calling_matches.as_slice() else {
            return Err(unavailable(format!(
                "one validated calling plan for `{callable_identity}`"
            )));
        };
        if matched_calling[*calling_index] {
            return Err(unavailable(format!(
                "one validated calling plan for `{callable_identity}`"
            )));
        }
        matched_calling[*calling_index] = true;
        let calling_app = &calling_applications[*calling_index];

        let (service_method, calling_plan) = build_native_service_method_and_calling(
            declarations,
            files,
            module,
            reviewed_services,
            selected_representations,
            trait_def,
            signature,
            &schema_declaration,
            &requirement_identity,
            boundary_row,
            calling_app,
            representation_target,
        )?;

        for opaque_use in &calling_plan.opaque_uses {
            representation_demands.push(PackagePolicyRepresentationDemand {
                opaque: opaque_use.opaque.clone(),
                calling: calling_plan.clone(),
            });
        }

        // `PackagePolicyBaseline.native_bindings` retains only native bindings
        // supplied by this reviewed package (`supplier_package == package`);
        // dependency-supplied bindings are owned and reviewed by their supplying package.
        if row.materialization.supplier_package == package {
            let producer =
                producer_from_materialization(&row.materialization, build_identity, package)?;
            let projected_binding = evaluated_provider_binding(&row.binding, producer, target)?;

            // Registration binds the body at the operation. A registrar with
            // only callback slots can share a single unspecialized ABI.
            for slot in calling_app
                .signature
                .callback_bindings
                .span(calling_app.signature.callback_binding_rows)
                .ok_or_else(incomplete)?
            {
                callback_slots.push((
                    row.boundary,
                    slot.static_machine_ordinal,
                    slot.requirement_identity.clone(),
                ));
            }
            let application = if calling_plan.abi.operands.is_empty()
                && boundary_decl.source.specialization.is_none()
            {
                PackagePolicyNativeApplication::Concrete(None)
            } else {
                let closed = if calling_plan.callbacks.binders.is_empty() {
                    canonical_closed_calling_application_key(
                        &requirement_identity,
                        &calling_plan.abi,
                        service_method.result_type_identity.as_deref(),
                    )?
                } else {
                    callable_identity.to_owned()
                };
                PackagePolicyNativeApplication::Concrete(Some(closed))
            };

            projected_bindings.push(PackagePolicyNativeBinding {
                application,
                method: service_method,
                binding: projected_binding,
            });
        }
        covered_boundaries.push(row.boundary);
    }

    if matched_calling.iter().any(|matched| !matched) {
        return Err(unavailable("every validated target calling application"));
    }

    let mut covered_unused_generic_count = 0usize;
    for (materialization, import) in &reviewed_bindings.unused_generic_imports {
        if let Some(binding) = project_unused_generic_import(
            declarations,
            files,
            module,
            reviewed_services,
            materialization,
            import,
            build_identity,
            exact_toolchain_sources,
            package,
            target,
        )? {
            projected_bindings.push(binding);
        }
        covered_unused_generic_count += 1;
    }

    projected_bindings.sort_by(|left, right| left.key().cmp(&right.key()));
    projected_bindings.dedup();
    representation_demands.sort_by(PackagePolicyRepresentationDemand::compare_application);
    representation_demands.dedup();
    covered_boundaries.sort_unstable();
    covered_boundaries.dedup();

    Ok(ProjectedNativeBindings {
        bindings: projected_bindings,
        representation_demands,
        covered_boundaries,
        callback_slots,
        covered_unused_generic_count,
    })
}

fn resolve_boundary_requirement<'a>(
    declarations: &'a PackageDeclarations,
    files: &SourceMap,
    service_id: semantic_vocabulary::ServiceId,
    requirement_text: &str,
    boundary_row: &terminal_psi::BoundaryMachineDeclaration,
    module: &TerminalModule,
    exact_toolchain_sources: &[(source_text::SourceId, [u8; 32])],
) -> Result<
    (
        &'a TraitDefinition,
        &'a StateSignature,
        PackageReviewNominalIdentity,
    ),
    Vec<Diagnostic>,
> {
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    let incomplete = || unavailable("the native binding's checked trait requirement");
    let owner_raw = declarations
        .service_owners
        .get((service_id.get() - 1) as usize)
        .copied()
        .flatten()
        .ok_or_else(incomplete)?;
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
    let Item::Trait(trait_def) = ast.root_item(handle) else {
        return Err(incomplete());
    };
    if !trait_def.is_boundary || !trait_def.lifetime_parameters.is_empty() {
        return Err(incomplete());
    }
    let trait_file = files
        .file_at(trait_def.name.source_span())
        .filter(|file| files.source_is_selected(file.source_id))
        .ok_or_else(incomplete)?;
    let trait_path = if trait_file.origin.is_toolchain() {
        trait_def.name.as_str(ast).to_owned()
    } else {
        format!(
            "{}::{}",
            trait_file.logical_filename().map_err(unavailable)?,
            trait_def.name.as_str(ast)
        )
    };
    let schema_declaration =
        nominal_identity_from_parts(trait_file, &trait_path, exact_toolchain_sources)?;

    let boundary_name = module
        .identities
        .text(boundary_row.identity)
        .unwrap_or(requirement_text);
    fn candidate_method_name(text: &str) -> &str {
        let head = text.split(",parameters(").next().unwrap_or(text);
        let trimmed = head.split(['<', '#']).next().unwrap_or(head);
        let tail = trimmed.rsplit("::").next().unwrap_or(trimmed);
        tail.split([')', ',', '\\']).next().unwrap_or(tail)
    }
    let expected_name = candidate_method_name(boundary_name);
    let mut sig_matches = ast
        .items
        .state_signatures(trait_def.machines)
        .iter()
        .map(|&sig| ast.items.state_signature(sig))
        .filter(|sig| {
            let name = sig.name.as_str(ast);
            name == expected_name
                || name == candidate_method_name(requirement_text)
                || requirement_text.ends_with(&format!("::{name}"))
        });
    let (Some(signature), None) = (sig_matches.next(), sig_matches.next()) else {
        return Err(incomplete());
    };
    Ok((trait_def, signature, schema_declaration))
}

#[allow(clippy::too_many_arguments)]
fn build_native_service_method_and_calling(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    module: &TerminalModule,
    reviewed_services: &[ReviewedService],
    selected_representations: &[PackagePolicyRepresentationSelection],
    trait_def: &TraitDefinition,
    signature: &StateSignature,
    schema_declaration: &PackageReviewNominalIdentity,
    requirement_identity: &PackageReviewNominalIdentity,
    boundary_row: &terminal_psi::BoundaryMachineDeclaration,
    calling_app: &BoundaryCallingApplication,
    representation_target: PackageReviewRepresentationTarget,
) -> Result<(PackagePolicyServiceMethod, PackagePolicyCallingPlan), Vec<Diagnostic>> {
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    let incomplete = || {
        unavailable(format!(
            "the complete native calling plan for {}",
            requirement_identity.path
        ))
    };
    if !trait_def.type_parameters.is_empty()
        || !calling_app.signature.callback_layout_rows.is_empty()
    {
        return Err(incomplete());
    }

    let source_params = ast.items.state_parameters(signature.parameters);
    if source_params.len() != calling_app.signature.parameters.len() {
        return Err(incomplete());
    }

    let trait_type_params = ast.items.type_parameters(trait_def.type_parameters);
    let sig_type_params = ast.items.type_parameters(signature.type_parameters);
    let mut const_substitutions: Vec<(&str, &str)> = Vec::new();
    let mut requirement_arguments: Vec<PackageReviewTypeIdentity> = Vec::new();
    for operand in &calling_app.abi.operands {
        let canonical_arg = match operand.kind {
            semantic_vocabulary::CallingOperandKind::Const => {
                let bare = operand
                    .identity
                    .strip_prefix("index-expression(")
                    .and_then(|rest| rest.strip_suffix(')'))
                    .unwrap_or(operand.identity.as_str());
                if let Some(digits) = bare
                    .strip_prefix("integer(")
                    .and_then(|rest| rest.strip_suffix(')'))
                    && let Some(param) = sig_type_params.get(operand.ordinal as usize)
                {
                    const_substitutions.push((param.name.as_str(ast), digits));
                }
                if operand.identity.starts_with("index-expression(") {
                    operand.identity.clone()
                } else {
                    format!("index-expression({})", operand.identity)
                }
            }
            semantic_vocabulary::CallingOperandKind::Type
            | semantic_vocabulary::CallingOperandKind::Value
            | semantic_vocabulary::CallingOperandKind::Machine
            | semantic_vocabulary::CallingOperandKind::Implementation
            | semantic_vocabulary::CallingOperandKind::Proposition
            | semantic_vocabulary::CallingOperandKind::Proof => operand.identity.clone(),
        };
        requirement_arguments.push(PackageReviewTypeIdentity {
            canonical: canonical_arg,
        });
    }
    let mut lifetimes = super::providers::ProviderRegions {
        names: &signature.lifetime_parameters,
        count: signature.lifetime_parameters.len(),
    };
    let mut parameters = Vec::with_capacity(source_params.len());
    let mut semantic_parameters = Vec::with_capacity(source_params.len());
    let mut parameter_type_identities = Vec::with_capacity(source_params.len());
    let mut param_refs = Vec::with_capacity(source_params.len());
    for (index, &param_handle) in source_params.iter().enumerate() {
        let param = ast.items.state_parameter(param_handle);
        let canonical = super::providers::provider_member_type_with_consts(
            declarations,
            files,
            trait_type_params,
            sig_type_params,
            &const_substitutions,
            param.type_reference,
            &mut lifetimes,
            false,
            0,
        )?;
        let name = param.name.as_str(ast).to_owned();
        let shape_root = calling_app.signature.parameters[index];
        parameters.push(PackageReviewSignatureParameter {
            name: name.clone(),
            type_identity: PackageReviewTypeIdentity {
                canonical: canonical.clone(),
            },
            is_const: param.is_const,
            is_mutable: param.is_mutable,
        });
        semantic_parameters.push(PackagePolicyCallingParameter {
            name,
            value_type: PackageReviewTypeIdentity {
                canonical: canonical.clone(),
            },
            is_mutable: param.is_mutable,
            is_const: param.is_const,
            shape_root,
        });
        parameter_type_identities.push(canonical);
        param_refs.push(param.type_reference);
    }

    let (result, result_type_identity, result_ref) = if signature.return_type.is_valid() {
        let canonical = super::providers::provider_member_type_with_consts(
            declarations,
            files,
            trait_type_params,
            sig_type_params,
            &const_substitutions,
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
            Some(signature.return_type),
        )
    } else {
        (None, None, None)
    };

    let shape_graph = PackageReviewBoundaryShapeGraph {
        shapes: calling_app
            .signature
            .shapes
            .iter()
            .map(|shape| PackageReviewBoundaryShape {
                class: shape.class,
                byte_size: shape.byte_size,
                alignment: shape.alignment,
            })
            .collect(),
        fields: calling_app
            .signature
            .fields
            .iter()
            .map(|field| PackageReviewBoundaryShapeField {
                shape: field.shape,
                byte_offset: field.byte_offset,
            })
            .collect(),
        parameters: calling_app.signature.parameters.clone(),
        result: calling_app.signature.result,
    };

    let mut machine_param_requirements: Vec<(u32, String, PackageReviewNominalIdentity)> =
        Vec::new();
    let static_parameters = ast
        .items
        .type_parameters(signature.type_parameters)
        .iter()
        .enumerate()
        .map(|(static_ordinal, param)| {
            let (owner_trait_sym, method_ordinal, trait_arguments) = match &param.kind {
                TypeParameterKind::Type => {
                    return Ok(PackagePolicyTypeParameter {
                        kind: PackagePolicyTypeParameterKind::Type,
                        bounds: PackageReviewDataProperties {
                            multiplicity: param.bounds.multiplicity,
                        },
                    });
                }
                TypeParameterKind::Const { type_reference } => {
                    // A const path can resolve to a nominal machine requirement.
                    // Its static-machine ordinal must agree with callback lowering.
                    if let Some((owner, ordinal)) = syntax
                        .resolved
                        .type_symbol(&syntax.dense_index, *type_reference)
                        .and_then(|symbol| syntax.resolved.trait_method(symbol))
                    {
                        if !matches!(
                            ast.type_references.type_reference(*type_reference),
                            TypeReferenceNode::Named(_)
                        ) {
                            return Err(incomplete());
                        }
                        (owner, ordinal, &[][..])
                    } else {
                        let canonical =
                            callables::declared_type(declarations, files, *type_reference, None)?;
                        return Ok(PackagePolicyTypeParameter {
                            kind: PackagePolicyTypeParameterKind::Const(
                                PackageReviewTypeIdentity { canonical },
                            ),
                            bounds: PackageReviewDataProperties {
                                multiplicity: param.bounds.multiplicity,
                            },
                        });
                    }
                }
                TypeParameterKind::Machine {
                    contract:
                        Some(syntax_trees::item::MachineParameterContract::Nominal {
                            trait_arguments,
                            ..
                        }),
                } => {
                    let param_sym = syntax
                        .resolved
                        .parameter_symbol(param.name.source_span())
                        .ok_or_else(incomplete)?;
                    let req_sym = syntax
                        .resolved
                        .nominal_contracts
                        .iter()
                        .find_map(|&(p, r)| (p == param_sym).then_some(r))
                        .ok_or_else(incomplete)?;
                    let (owner_trait_sym, method_ordinal) = syntax
                        .resolved
                        .trait_method(req_sym)
                        .ok_or_else(incomplete)?;
                    (
                        owner_trait_sym,
                        method_ordinal,
                        ast.type_references.type_reference_handles(*trait_arguments),
                    )
                }
                TypeParameterKind::Implementation
                | TypeParameterKind::Value { .. }
                | TypeParameterKind::Proof { .. }
                | TypeParameterKind::Machine { .. }
                | TypeParameterKind::Proposition { .. }
                | TypeParameterKind::SomeType => return Err(incomplete()),
            };
            let mut cb_trait_matches = ast.root_item_handles().iter().copied().filter(|&h| {
                syntax.resolved.item_symbol(&syntax.dense_index, h) == Some(owner_trait_sym)
            });
            let (Some(cb_trait_handle), None) = (cb_trait_matches.next(), cb_trait_matches.next())
            else {
                return Err(incomplete());
            };
            let Item::Trait(cb_trait) = ast.root_item(cb_trait_handle) else {
                return Err(incomplete());
            };
            let cb_file = files
                .file_at(cb_trait.name.source_span())
                .filter(|f| files.source_is_selected(f.source_id))
                .ok_or_else(incomplete)?;
            let cb_trait_path = format!(
                "{}::{}",
                cb_file.logical_filename().map_err(unavailable)?,
                cb_trait.name.as_str(ast)
            );
            let cb_trait_identity = nominal_identity_from_parts(
                cb_file,
                &cb_trait_path,
                files.toolchain_source_identities().map_err(unavailable)?,
            )?;
            let cb_sig_handle = ast
                .items
                .state_signatures(cb_trait.machines)
                .get(method_ordinal as usize)
                .copied()
                .ok_or_else(incomplete)?;
            let cb_sig = ast.items.state_signature(cb_sig_handle);
            let mut cb_req_identity = cb_trait_identity.clone();
            cb_req_identity.path.push_str("::");
            cb_req_identity.path.push_str(cb_sig.name.as_str(ast));
            let mut projected_args = Vec::new();
            for &arg in trait_arguments {
                projected_args.push(PackageReviewTypeIdentity {
                    canonical: callables::declared_type(declarations, files, arg, None)?,
                });
            }
            machine_param_requirements.push((
                static_ordinal as u32,
                param.name.as_str(ast).to_owned(),
                cb_req_identity.clone(),
            ));
            Ok(PackagePolicyTypeParameter {
                kind: PackagePolicyTypeParameterKind::Machine(
                    PackagePolicyMachineParameterContract::Nominal {
                        trait_identity: cb_trait_identity,
                        requirement_identity: cb_req_identity,
                        trait_arguments: projected_args,
                    },
                ),
                bounds: PackageReviewDataProperties {
                    multiplicity: param.bounds.multiplicity,
                },
            })
        })
        .collect::<Result<Vec<_>, _>>()?;

    let callback_binding_rows = calling_app
        .signature
        .callback_bindings
        .span(calling_app.signature.callback_binding_rows)
        .ok_or_else(incomplete)?;
    let mut callback_binders = Vec::with_capacity(callback_binding_rows.len());
    for row in callback_binding_rows {
        let (static_parameter_ordinal, param_name, req_identity) = machine_param_requirements
            .get(row.static_machine_ordinal as usize)
            .ok_or_else(incomplete)?;
        let mut param_identity = requirement_identity.clone();
        param_identity.path.push_str("::");
        param_identity.path.push_str(param_name);
        callback_binders.push(PackagePolicyCallbackBinder {
            parameter: param_identity,
            static_parameter_ordinal: *static_parameter_ordinal,
            static_machine_ordinal: row.static_machine_ordinal,
            requirement: req_identity.clone(),
        });
    }

    let native_rows = calling_app
        .signature
        .native_parameters
        .span(calling_app.signature.native_parameter_rows)
        .ok_or_else(incomplete)?;
    let mut native_parameters = Vec::with_capacity(native_rows.len());
    let mut callback_demands = Vec::new();
    let mut callback_materializations = Vec::new();
    for native_param in native_rows {
        match (native_param.origin, native_param.shape) {
            (
                BoundaryNativeParameterOrigin::SemanticFormal { formal_ordinal },
                BoundaryNativeParameterShape::Semantic(shape_root),
            ) => {
                let formal = semantic_parameters
                    .get(formal_ordinal as usize)
                    .ok_or_else(incomplete)?;
                native_parameters.push(PackagePolicyNativeParameter {
                    name: formal.name.clone(),
                    origin: PackagePolicyNativeParameterOrigin::SemanticFormal {
                        formal_ordinal,
                        shape_root,
                    },
                });
            }
            (
                BoundaryNativeParameterOrigin::PrivateCallback {
                    binder,
                    requirement,
                },
                BoundaryNativeParameterShape::TargetFunctionPointer {
                    byte_size,
                    alignment,
                },
            ) => {
                let binder_index = callback_binding_rows
                    .iter()
                    .position(|row| row.binder == binder && row.requirement == requirement)
                    .ok_or_else(incomplete)? as u32;
                let cb_param = signature
                    .native_callback_parameters
                    .iter()
                    .find(|cb| cb.native_ordinal == native_param.native_ordinal)
                    .ok_or_else(incomplete)?;
                let req_identity = callback_binders
                    .get(binder_index as usize)
                    .ok_or_else(incomplete)?
                    .requirement
                    .clone();
                native_parameters.push(PackagePolicyNativeParameter {
                    name: cb_param.name.as_str(ast).to_owned(),
                    origin: PackagePolicyNativeParameterOrigin::PrivateCallback {
                        binder_index,
                        byte_size,
                        alignment,
                    },
                });
                let destination = PackagePolicyCallbackDestination::Parameter {
                    native_ordinal: native_param.native_ordinal,
                };
                callback_demands.push(PackagePolicyCallbackDemand {
                    destination: destination.clone(),
                    requirement: req_identity,
                });
                callback_materializations.push(PackagePolicyCallbackMaterialization {
                    binder_index,
                    destination,
                });
            }
            _ => return Err(incomplete()),
        }
    }
    callback_demands.sort();
    callback_materializations.sort();
    let callbacks = PackagePolicyCallbacks::whole_parameter(
        callback_binders,
        callback_demands,
        callback_materializations,
    );

    let physical_contract = calling::project(&calling_app.plan);

    let opaque_uses = collect_calling_opaque_uses(
        declarations,
        files,
        selected_representations,
        calling_app,
        &param_refs,
        result_ref,
        &native_parameters,
        &physical_contract,
    )?;

    let mut abi = calling_app.abi.clone();
    abi.requirement_identity = canonical_named_callable_key(
        requirement_identity,
        &parameters,
        &parameter_type_identities,
        result_type_identity.as_deref(),
    )?;
    abi.declaring_application = canonical_unapplied_trait_key(schema_declaration)?;

    let calling_static_parameters =
        if calling_app.abi.operands.is_empty() && callbacks.binders.is_empty() {
            Vec::new()
        } else {
            static_parameters
        };
    let calling_plan = PackagePolicyCallingPlan {
        abi,
        boundary_trait: schema_declaration.clone(),
        boundary_arguments: Vec::new(),
        boundary_lifetime_parameter_count: 0,
        boundary_lifetime_arguments: Vec::new(),
        application_lifetime_parameter_count: 0,
        requirement: requirement_identity.clone(),
        requirement_trait: schema_declaration.clone(),
        requirement_arguments: requirement_arguments.clone(),
        requirement_lifetime_arguments: Vec::new(),
        requirement_lifetime_parameter_count: u32::try_from(lifetimes.count)
            .map_err(|_| incomplete())?,
        static_parameters: calling_static_parameters.clone(),
        target: representation_target,
        shape_graph,
        semantic_parameters,
        semantic_result: match boundary_row.completion {
            semantic_vocabulary::BoundaryCompletion::NormalReturn => result.clone(),
            semantic_vocabulary::BoundaryCompletion::External(_) => None,
        },
        dispatch_only_formal: calling_app.dispatch_only_formal,
        native_parameters,
        callbacks,
        opaque_uses,
        physical: physical_contract,
    };

    let mut authority_reach = Vec::new();
    let mut service_reach_names = Vec::new();
    for &reach_id in &boundary_row.published_service_ceiling {
        let reviewed = reviewed_services
            .iter()
            .find(|service| service.id == reach_id)
            .ok_or_else(|| unavailable("a checked service declaration"))?;
        authority_reach.push(reviewed.identity.clone());
        let name = module
            .interfaces
            .services
            .iter()
            .find(|service| service.id == reach_id)
            .and_then(|service| module.identities.text(service.identity))
            .ok_or_else(incomplete)?;
        service_reach_names.push(name.to_owned());
    }
    authority_reach.sort();
    authority_reach.dedup();
    service_reach_names.sort();
    service_reach_names.dedup();

    let (may_suspend, may_block) =
        boundary_row
            .declaration
            .as_ref()
            .map_or((false, false), |decl| {
                (
                    decl.source.published_may_suspend,
                    decl.source.published_may_block,
                )
            });
    let terminates_guarantee = boundary_row.unconditional_termination;

    let service_method = PackagePolicyServiceMethod {
        completion: boundary_row.completion,
        name: signature.name.as_str(ast).to_owned(),
        requirement_owner: schema_declaration.clone(),
        requirement: requirement_identity.clone(),
        signature: PackagePolicyServiceSignature {
            schema_arguments: Vec::new(),
            schema_lifetime_parameter_count: 0,
            schema_lifetime_arguments: Vec::new(),
            application_lifetime_parameter_count: 0,
            requirement_arguments,
            requirement_lifetime_arguments: Vec::new(),
            requirement_lifetime_parameter_count: u32::try_from(lifetimes.count)
                .map_err(|_| incomplete())?,
            static_parameters: calling_static_parameters,
            parameters,
            result,
        },
        authority: PackagePolicyServiceAuthority {
            service_reach: authority_reach,
            synchronous_invocations: Vec::new(),
            progress_premises: Vec::new(),
        },
        parameter_count: source_params.len(),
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
        terminates_guarantee,
        termination_premises: Vec::new(),
        identities: Default::default(),
        calling: vec![calling_plan.clone()],
    };

    Ok((service_method, calling_plan))
}

#[allow(clippy::too_many_arguments)]
fn collect_calling_opaque_uses(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    selected_representations: &[PackagePolicyRepresentationSelection],
    calling_app: &BoundaryCallingApplication,
    param_refs: &[TypeReferenceHandle],
    result_ref: Option<TypeReferenceHandle>,
    native_parameters: &[PackagePolicyNativeParameter],
    physical: &PackagePolicyPhysicalCallingContract,
) -> Result<Vec<PackagePolicyCallingOpaqueUse>, Vec<Diagnostic>> {
    if calling_app.opaque_applications.is_empty() {
        return Ok(Vec::new());
    }
    let incomplete = || unavailable("the complete opaque representation uses in calling plan");
    let mut uses_by_opaque: Vec<PackagePolicyCallingOpaqueUse> = Vec::new();
    let mut matched_roots = vec![false; calling_app.opaque_applications.len()];

    let mut record_occurrence =
        |selection: &PackagePolicyRepresentationSelection,
         carrier_shape_root: u16,
         role: BoundaryOpaqueRepresentationMovementRole,
         path: Vec<PackageReviewOpaqueRepresentationPathElement>,
         placement: PackageReviewBoundaryValuePlacement| {
            if let Some(pos) = calling_app
                .opaque_applications
                .iter()
                .position(|app| app.shape_root == carrier_shape_root)
            {
                matched_roots[pos] = true;
            }
            let occurrence = PackageReviewOpaqueRepresentationOccurrence {
                carrier_shape_root,
                role,
                path,
                placement,
            };
            if let Some(existing) = uses_by_opaque
                .iter_mut()
                .find(|use_| use_.opaque == selection.opaque)
            {
                existing.occurrences.push(occurrence);
            } else {
                uses_by_opaque.push(PackagePolicyCallingOpaqueUse {
                    opaque: selection.opaque.clone(),
                    carrier: selection.carrier.clone(),
                    selection_owner: selection.selection_owner,
                    application: selection.application.clone(),
                    origin: selection.origin,
                    lifecycle: selection.lifecycle,
                    copy_disposition: selection.copy_disposition,
                    occurrences: vec![occurrence],
                });
            }
        };

    for (formal_ordinal, &type_ref) in param_refs.iter().enumerate() {
        let Some(selection) = resolve_direct_opaque_selection(
            declarations,
            files,
            type_ref,
            selected_representations,
        )?
        else {
            continue;
        };
        let native_ordinal = native_parameters
            .iter()
            .position(|param| {
                matches!(
                    param.origin,
                    PackagePolicyNativeParameterOrigin::SemanticFormal {
                        formal_ordinal: candidate,
                        ..
                    } if candidate as usize == formal_ordinal
                )
            })
            .ok_or_else(incomplete)?;
        let placement = physical
            .parameters
            .get(native_ordinal)
            .ok_or_else(incomplete)?
            .clone();
        let shape_root = calling_app.signature.parameters[formal_ordinal];
        record_occurrence(
            selection,
            shape_root,
            BoundaryOpaqueRepresentationMovementRole::Parameter {
                formal_ordinal: u32::try_from(formal_ordinal).map_err(|_| incomplete())?,
                native_ordinal: u32::try_from(native_ordinal).map_err(|_| incomplete())?,
            },
            Vec::new(),
            placement,
        );
    }

    if let Some(type_ref) = result_ref
        && let Some(selection) = resolve_direct_opaque_selection(
            declarations,
            files,
            type_ref,
            selected_representations,
        )?
    {
        let shape_root = calling_app.signature.result.ok_or_else(incomplete)?;
        let placement = physical.result.clone().ok_or_else(incomplete)?;
        record_occurrence(
            selection,
            shape_root,
            BoundaryOpaqueRepresentationMovementRole::Result,
            Vec::new(),
            placement,
        );
    }

    if matched_roots.iter().any(|matched| !matched) {
        return Err(incomplete());
    }
    for use_ in &mut uses_by_opaque {
        use_.occurrences.sort();
    }
    uses_by_opaque.sort();
    Ok(uses_by_opaque)
}

fn resolve_direct_opaque_selection<'a>(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    mut reference: TypeReferenceHandle,
    selected_representations: &'a [PackagePolicyRepresentationSelection],
) -> Result<Option<&'a PackagePolicyRepresentationSelection>, Vec<Diagnostic>> {
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    while let TypeReferenceNode::Constrained { base_type, .. } =
        ast.type_references.type_reference(reference)
    {
        reference = *base_type;
    }
    let TypeReferenceNode::Named(_) = ast.type_references.type_reference(reference) else {
        return Ok(None);
    };
    let Some(symbol) = syntax.resolved.type_symbol(&syntax.dense_index, reference) else {
        return Ok(None);
    };
    let mut matches =
        ast.root_item_handles().iter().copied().filter(|&handle| {
            syntax.resolved.item_symbol(&syntax.dense_index, handle) == Some(symbol)
        });
    let (Some(handle), None) = (matches.next(), matches.next()) else {
        return Ok(None);
    };
    let Item::Data(data) = ast.root_item(handle) else {
        return Ok(None);
    };
    if data.supply_mode != language_core::DataSupplyMode::BoundaryOpaque {
        return Ok(None);
    }
    let file = files
        .file_at(data.name.source_span())
        .filter(|file| files.source_is_selected(file.source_id))
        .ok_or_else(|| unavailable("the opaque parameter's checked declaration"))?;
    let path = format!(
        "{}::{}",
        file.logical_filename().map_err(unavailable)?,
        data.name.as_str(ast)
    );
    let nominal = nominal_identity_from_parts(
        file,
        &path,
        files.toolchain_source_identities().map_err(unavailable)?,
    )?;
    let selection = selected_representations
        .iter()
        .find(|selection| selection.opaque == nominal)
        .ok_or_else(|| unavailable("the selected representation for an opaque calling type"))?;
    Ok(Some(selection))
}

fn canonical_nominal_key(
    identity: &PackageReviewNominalIdentity,
) -> Result<String, Vec<Diagnostic>> {
    use application_identity::type_identity::{
        encoding::{atom, bare, byte_atom, compound},
        vocabulary::{Label, NameForm, OwnerForm},
    };
    let owner = match identity.owner {
        PackageReviewNominalOwner::Package(package) => {
            byte_atom(OwnerForm::Package, &package.digest())
        }
        PackageReviewNominalOwner::ToolchainSource(_) => bare(OwnerForm::Toolchain),
        PackageReviewNominalOwner::Unresolved => {
            return Err(unavailable("a resolved nominal owner for calling ABI key"));
        }
    };
    Ok(compound(
        NameForm::Nominal,
        [owner, atom(Label::Path, &identity.path)],
    ))
}

pub(super) fn canonical_unapplied_trait_key(
    schema: &PackageReviewNominalIdentity,
) -> Result<String, Vec<Diagnostic>> {
    use application_identity::type_identity::encoding::{CoordinateTag, atom};
    let nominal = canonical_nominal_key(schema)?;
    Ok(format!(
        "trait-application({},arguments(),lifetimes())",
        atom(CoordinateTag::Declaration, &nominal)
    ))
}

fn result_dispatch_from_type_identity(result_type: Option<&str>) -> String {
    fn strip_compound<'a>(input: &'a str, tag: &str) -> Option<&'a str> {
        input
            .strip_prefix(tag)?
            .strip_prefix('(')?
            .strip_suffix(')')
    }
    fn top_level_args(input: &str) -> Vec<&str> {
        let mut args = Vec::new();
        let bytes = input.as_bytes();
        let mut depth = 0usize;
        let mut start = 0usize;
        let mut index = 0usize;
        while index < bytes.len() {
            match bytes[index] {
                b'\\' => index += 2,
                b'(' => {
                    depth += 1;
                    index += 1;
                }
                b')' => {
                    depth = depth.saturating_sub(1);
                    index += 1;
                }
                b',' if depth == 0 => {
                    args.push(&input[start..index]);
                    index += 1;
                    start = index;
                }
                _ => index += 1,
            }
        }
        if start < bytes.len() {
            args.push(&input[start..]);
        }
        args
    }
    let Some(mut current) = result_type else {
        return String::new();
    };
    let mut terms: Vec<(u8, String)> = Vec::new();
    loop {
        if let Some(inner) = strip_compound(current, "ref")
            .or_else(|| strip_compound(current, "mut-ref"))
            .or_else(|| strip_compound(current, "write-ref"))
        {
            let args = top_level_args(inner);
            let Some(referee) = args.first() else {
                break;
            };
            current = referee;
            continue;
        }
        if let Some(inner) = strip_compound(current, "constrained") {
            let args = top_level_args(inner);
            let Some(&base) = args.first() else {
                break;
            };
            for &constraint in &args[1..] {
                if let Some(body) = strip_compound(constraint, "arithmetic-domain")
                    && let Some(name) = strip_compound(body, "name")
                {
                    terms.push((0, format!("arithmetic:{name}")));
                } else if strip_compound(constraint, "compiler-domain").is_some() {
                    terms.push((1, format!("compiler:{constraint}")));
                } else if let Some(body) = strip_compound(constraint, "declared-domain") {
                    let name = strip_compound(body, "name").unwrap_or(body);
                    terms.push((2, format!("declared:{name}")));
                }
            }
            current = base;
            continue;
        }
        break;
    }
    terms.sort();
    terms.dedup();
    terms
        .into_iter()
        .map(|(_, term)| term)
        .collect::<Vec<_>>()
        .join("&")
}

fn canonical_named_callable_key(
    requirement: &PackageReviewNominalIdentity,
    parameters: &[PackageReviewSignatureParameter],
    parameter_type_identities: &[String],
    result_type_identity: Option<&str>,
) -> Result<String, Vec<Diagnostic>> {
    use application_identity::type_identity::{
        encoding::{CoordinateTag, atom},
        vocabulary::Spelled,
    };
    let nominal = canonical_nominal_key(requirement)?;
    let parameter_tag = CoordinateTag::Parameter.spelling();
    let mutable_tag = CoordinateTag::Mutable.spelling();
    let const_tag = CoordinateTag::Const.spelling();
    let mut encoded_params = String::new();
    for (index, (parameter, type_identity)) in
        parameters.iter().zip(parameter_type_identities).enumerate()
    {
        if index > 0 {
            encoded_params.push(',');
        }
        encoded_params.push_str(parameter_tag);
        encoded_params.push('(');
        encoded_params.push_str(mutable_tag);
        encoded_params.push('(');
        encoded_params.push_str(if parameter.is_mutable { "yes" } else { "no" });
        encoded_params.push_str("),");
        encoded_params.push_str(const_tag);
        encoded_params.push('(');
        encoded_params.push_str(if parameter.is_const { "yes" } else { "no" });
        encoded_params.push_str("),");
        encoded_params.push_str(type_identity);
        encoded_params.push(')');
    }
    let result_dispatch = result_dispatch_from_type_identity(result_type_identity);
    Ok(format!(
        "named-callable({},{},{})",
        atom(CoordinateTag::Path, &nominal),
        atom(CoordinateTag::Parameters, &encoded_params),
        atom(CoordinateTag::ResultDispatch, &result_dispatch),
    ))
}

fn canonical_closed_calling_application_key(
    requirement: &PackageReviewNominalIdentity,
    abi: &semantic_vocabulary::CallingAbiIdentity,
    result_type_identity: Option<&str>,
) -> Result<String, Vec<Diagnostic>> {
    use application_identity::type_identity::encoding::{CoordinateTag, atom, compound};
    let nominal = canonical_nominal_key(requirement)?;
    let mut local_arguments = Vec::with_capacity(abi.operands.len());
    for (expected_ordinal, operand) in abi.operands.iter().enumerate() {
        if usize::try_from(operand.ordinal).ok() != Some(expected_ordinal) {
            return Err(unavailable(format!(
                "a contiguous closed calling application for `{}`",
                requirement.path
            )));
        }
        local_arguments.push(operand.identity.clone());
    }
    let closed_params = compound(
        CoordinateTag::ClosedRequirement,
        [
            atom(CoordinateTag::Template, &abi.requirement_identity),
            atom(CoordinateTag::TraitApplication, &abi.declaring_application),
            compound(CoordinateTag::LocalArguments, local_arguments),
            atom(CoordinateTag::Parameters, ""),
        ],
    );
    let result_dispatch = result_dispatch_from_type_identity(result_type_identity);
    Ok(format!(
        "named-callable({},{},{})",
        atom(CoordinateTag::Path, &nominal),
        atom(CoordinateTag::Parameters, &closed_params),
        atom(CoordinateTag::ResultDispatch, &result_dispatch),
    ))
}

#[allow(clippy::too_many_arguments)]
fn project_unused_generic_import(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    module: &TerminalModule,
    reviewed_services: &[ReviewedService],
    materialization: &NativeBindingMaterialization,
    import: &EvaluatedForeignImport,
    build_identity: &PackageReviewNominalIdentity,
    exact_toolchain_sources: &[(source_text::SourceId, [u8; 32])],
    package: PackageKeyIdentity,
    target: TargetProfile,
) -> Result<Option<PackagePolicyNativeBinding>, Vec<Diagnostic>> {
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    let incomplete = || {
        unavailable(format!(
            "the complete unused generic native binding `{}`",
            materialization.requirement_identity
        ))
    };
    if materialization.target != target.target_name()
        || materialization.source_occurrence_digest == [0; 32]
        || materialization.service_declaration == [0; 32]
    {
        return Err(incomplete());
    }

    let mut matched_schema: Option<(
        &terminal_psi::TerminalServiceSchema,
        &service_surface::ServiceMethod,
    )> = None;
    for schema in &module.interfaces.service_schemas {
        if schema.surface.declaration_commitment() != materialization.service_declaration {
            continue;
        }
        let mut methods = schema.surface.methods.iter().filter(|method| {
            schema.surface.identity_text(method.requirement_identity)
                == materialization.requirement_identity
        });
        let Some(method) = methods.next() else {
            continue;
        };
        if methods.next().is_some() {
            return Err(incomplete());
        }
        if let Some((existing_schema, _)) = matched_schema {
            if existing_schema.application != schema.application
                || !std::sync::Arc::ptr_eq(&existing_schema.surface, &schema.surface)
            {
                return Err(incomplete());
            }
        } else {
            matched_schema = Some((schema, method));
        }
    }
    let Some((schema, surface_method)) = matched_schema else {
        return Err(incomplete());
    };

    let mut services = module
        .interfaces
        .services
        .iter()
        .filter(|service| service.identity == schema.application);
    let (trait_def, _trait_file, schema_declaration) = match (services.next(), services.next()) {
        (Some(service_row), None) => {
            let reviewed_service = reviewed_services
                .iter()
                .find(|service| service.id == service_row.id)
                .ok_or_else(|| unavailable("a checked service declaration"))?;
            let owner_raw = declarations
                .service_owners
                .get((service_row.id.get() - 1) as usize)
                .copied()
                .flatten()
                .ok_or_else(incomplete)?;
            let mut trait_matches = ast.root_item_handles().iter().copied().filter(|&handle| {
                syntax
                    .resolved
                    .item_symbol(&syntax.dense_index, handle)
                    .map(|symbol| symbol.raw())
                    == Some(owner_raw)
            });
            let (Some(trait_handle), None) = (trait_matches.next(), trait_matches.next()) else {
                return Err(incomplete());
            };
            let Item::Trait(trait_def) = ast.root_item(trait_handle) else {
                return Err(incomplete());
            };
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
            if schema_declaration != reviewed_service.identity.declaration {
                return Err(incomplete());
            }
            (trait_def, trait_file, schema_declaration)
        }
        (None, None) => {
            use application_identity::type_identity::{
                encoding::{CoordinateTag as Tag, atom, byte_atom, compound},
                vocabulary::{Label, NameForm, OwnerForm},
            };
            let expected_trait_name = schema.surface.identity_text(schema.surface.trait_name);
            let mut trait_matches = ast.root_item_handles().iter().filter_map(|&handle| {
                let Item::Trait(trait_def) = ast.root_item(handle) else {
                    return None;
                };
                if !trait_def.is_boundary {
                    return None;
                }
                let trait_file = files
                    .file_at(trait_def.name.source_span())
                    .filter(|file| files.source_is_selected(file.source_id))?;
                if trait_file.package_identity != schema.surface.trait_package_identity {
                    return None;
                }
                let raw_name = trait_def.name.as_str(ast);
                let module_path = if !trait_file.origin.is_toolchain() {
                    trait_file
                        .logical_filename()
                        .ok()
                        .map(|filename| format!("{filename}::{raw_name}"))
                } else {
                    None
                };
                let nominal_path = module_path.as_deref().unwrap_or(raw_name);
                let canonical_name = if let Some(pkg) = trait_file.package_identity {
                    let owner_nominal = compound(
                        NameForm::Nominal,
                        [
                            byte_atom(OwnerForm::Package, &pkg.digest()),
                            atom(Label::Path, nominal_path),
                        ],
                    );
                    Some(compound(
                        Tag::TraitApplication,
                        [
                            atom(Tag::Declaration, &owner_nominal),
                            compound(Tag::Arguments, std::iter::empty::<String>()),
                            compound(Tag::Lifetimes, std::iter::empty::<String>()),
                        ],
                    ))
                } else if trait_file.origin.is_toolchain() {
                    let owner_nominal = compound(
                        NameForm::Nominal,
                        [atom(OwnerForm::Toolchain, ""), atom(Label::Path, raw_name)],
                    );
                    Some(compound(
                        Tag::TraitApplication,
                        [
                            atom(Tag::Declaration, &owner_nominal),
                            compound(Tag::Arguments, std::iter::empty::<String>()),
                            compound(Tag::Lifetimes, std::iter::empty::<String>()),
                        ],
                    ))
                } else {
                    None
                };
                let declaration_name = match (trait_file.package_identity, module_path.as_deref()) {
                    (Some(pkg), Some(path)) => Some(
                        application_identity::type_identity::package_declaration_identity(
                            pkg, path,
                        ),
                    ),
                    (None, Some(path)) => Some(path.to_owned()),
                    _ => None,
                };
                (raw_name == expected_trait_name
                    || canonical_name.as_deref() == Some(expected_trait_name)
                    || declaration_name.as_deref() == Some(expected_trait_name))
                .then_some((trait_def, trait_file))
            });
            let (Some((trait_def, trait_file)), None) =
                (trait_matches.next(), trait_matches.next())
            else {
                return Err(incomplete());
            };
            let trait_path = format!(
                "{}::{}",
                trait_file.logical_filename().map_err(unavailable)?,
                trait_def.name.as_str(ast)
            );
            let schema_declaration =
                nominal_identity_from_parts(trait_file, &trait_path, exact_toolchain_sources)?;
            (trait_def, trait_file, schema_declaration)
        }
        _ => return Err(incomplete()),
    };

    let mut sig_matches = ast
        .items
        .state_signatures(trait_def.machines)
        .iter()
        .copied()
        .map(|sig_handle| ast.items.state_signature(sig_handle))
        .filter(|sig| sig.name.as_str(ast) == surface_method.name);
    let (Some(signature), None) = (sig_matches.next(), sig_matches.next()) else {
        return Err(incomplete());
    };
    if trait_def.type_parameters.is_empty() && signature.type_parameters.is_empty() {
        return Err(incomplete());
    }

    let method_name = signature.name.as_str(ast).to_owned();
    let mut requirement_identity = schema_declaration.clone();
    requirement_identity.path.push_str("::");
    requirement_identity.path.push_str(&method_name);

    let custom_calling_policy = selected_unused_calling_policy(
        declarations,
        files,
        module,
        schema.application,
        exact_toolchain_sources,
    )?;

    if materialization.supplier_package != package {
        return Ok(None);
    }

    let trait_type_params = ast.items.type_parameters(trait_def.type_parameters);
    let sig_type_params = ast.items.type_parameters(signature.type_parameters);
    let mut lifetimes = super::providers::ProviderRegions {
        names: &signature.lifetime_parameters,
        count: signature.lifetime_parameters.len(),
    };
    let source_params = ast.items.state_parameters(signature.parameters);
    let mut parameters = Vec::with_capacity(source_params.len());
    let mut parameter_type_identities = Vec::with_capacity(source_params.len());
    for &param_handle in source_params {
        let param = ast.items.state_parameter(param_handle);
        let canonical = super::providers::provider_member_type(
            declarations,
            files,
            trait_type_params,
            sig_type_params,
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
        let canonical = super::providers::provider_member_type(
            declarations,
            files,
            trait_type_params,
            sig_type_params,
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

    let static_parameters = sig_type_params
        .iter()
        .map(|param| match &param.kind {
            TypeParameterKind::Type => Ok(PackagePolicyTypeParameter {
                kind: PackagePolicyTypeParameterKind::Type,
                bounds: PackageReviewDataProperties {
                    multiplicity: param.bounds.multiplicity,
                },
            }),
            TypeParameterKind::Const { type_reference } => {
                let canonical =
                    callables::declared_type(declarations, files, *type_reference, None)?;
                Ok(PackagePolicyTypeParameter {
                    kind: PackagePolicyTypeParameterKind::Const(PackageReviewTypeIdentity {
                        canonical,
                    }),
                    bounds: PackageReviewDataProperties {
                        multiplicity: param.bounds.multiplicity,
                    },
                })
            }
            TypeParameterKind::Implementation
            | TypeParameterKind::Value { .. }
            | TypeParameterKind::Proof { .. }
            | TypeParameterKind::Machine { .. }
            | TypeParameterKind::Proposition { .. }
            | TypeParameterKind::SomeType => Err(incomplete()),
        })
        .collect::<Result<Vec<_>, _>>()?;

    if signature.contract_axes.reaches.is_open() {
        return Err(unavailable("the generic import's reach limit"));
    }
    let mut authority_reach = Vec::new();
    for &reach_ref in ast
        .type_references
        .type_reference_handles(signature.service_reaches)
    {
        authority_reach.push(super::super::traits::resolved_public_service_reach(
            declarations,
            files,
            reach_ref,
            &schema_declaration.path,
        )?);
    }
    authority_reach.sort();
    authority_reach.dedup();

    let declaration = canonical_named_callable_key(
        &requirement_identity,
        &parameters,
        &parameter_type_identities,
        result_type_identity.as_deref(),
    )?;
    let service_method = PackagePolicyServiceMethod {
        completion: terminal_psi::BoundaryCompletion::default(),
        name: method_name,
        requirement_owner: schema_declaration,
        requirement: requirement_identity,
        signature: PackagePolicyServiceSignature {
            schema_arguments: Vec::new(),
            schema_lifetime_parameter_count: 0,
            schema_lifetime_arguments: Vec::new(),
            application_lifetime_parameter_count: 0,
            requirement_arguments: Vec::new(),
            requirement_lifetime_arguments: Vec::new(),
            requirement_lifetime_parameter_count: u32::try_from(lifetimes.count)
                .map_err(|_| incomplete())?,
            static_parameters,
            parameters,
            result,
        },
        authority: PackagePolicyServiceAuthority {
            service_reach: authority_reach,
            synchronous_invocations: Vec::new(),
            progress_premises: Vec::new(),
        },
        parameter_count: source_params.len(),
        parameter_type_identities,
        entry_claims: Vec::new(),
        has_result: result_type_identity.is_some(),
        result_type_identity,
        domain_memberships: Vec::new(),
        result_claims: Vec::new(),
        service_reach: surface_method.service_reach.clone(),
        synchronous_invocations: Vec::new(),
        may_suspend: surface_method.may_suspend,
        may_block: surface_method.may_block,
        admitted_same_stack_bytes: surface_method.admitted_same_stack_bytes,
        terminates_guarantee: surface_method.terminates_guarantee,
        termination_premises: Vec::new(),
        identities: Default::default(),
        calling: Vec::new(),
    };

    let producer = producer_from_materialization(materialization, build_identity, package)?;
    let projected_binding = evaluated_provider_binding(
        &EvaluatedNativeBinding::Import(import.clone()),
        producer,
        target,
    )?;

    Ok(Some(PackagePolicyNativeBinding {
        application: PackagePolicyNativeApplication::UnusedGeneric {
            declaration,
            unbound_parameters: sig_type_params
                .iter()
                .map(|param| param.name.as_str(ast).to_owned())
                .collect(),
            custom_calling_policy,
            source_occurrence: materialization.source_occurrence_digest,
            evaluation: import.receipt().identity_digest(),
        },
        method: service_method,
        binding: projected_binding,
    }))
}

fn selected_unused_calling_policy(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    module: &TerminalModule,
    declaring_application: terminal_psi::TerminalIdentityIndex,
    exact_toolchain_sources: &[(source_text::SourceId, [u8; 32])],
) -> Result<Option<PackageReviewNominalIdentity>, Vec<Diagnostic>> {
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    let mut policy = None;
    for request in &module.interfaces.calling_policy_requests {
        for instance in request
            .instances
            .as_ref()
            .map_err(|reasons| unavailable(reasons.join(", ")))?
        {
            if instance.declaring_application != declaring_application {
                continue;
            }
            let terminal_psi::TargetMachineCallable::Machine(machine_id) =
                *instance.policy.as_ref().map_err(unavailable)?
            else {
                return Err(unavailable(
                    "the generic import's selected calling policy machine",
                ));
            };
            let mut body_matches = declarations
                .bodies
                .iter()
                .filter(|(_, candidate)| *candidate == machine_id);
            let (Some((symbol_raw, _)), None) = (body_matches.next(), body_matches.next()) else {
                return Err(unavailable(
                    "the generic import's checked calling policy declaration",
                ));
            };
            let mut policy_matches = ast.root_item_handles().iter().filter_map(|&handle| {
                let item_sym = syntax.resolved.item_symbol(&syntax.dense_index, handle)?;
                match ast.root_item(handle) {
                    Item::Machine(machine_def) if item_sym.raw() == *symbol_raw => Some((
                        machine_def.name.source_span(),
                        machine_def.name.as_str(ast).to_owned(),
                    )),
                    Item::Conformance(conformance) => {
                        let members = ast.items.conformance_members(conformance.members);
                        members.iter().enumerate().find_map(|(ordinal, member)| {
                            let member_sym = syntax
                                .resolved
                                .conformance_member_symbol(item_sym.raw(), ordinal)?;
                            if member_sym.raw() != *symbol_raw {
                                return None;
                            }
                            let syntax_trees::item::ConformanceMember::Machine(machine) = member
                            else {
                                return None;
                            };
                            let owner_name = conformance
                                .alias
                                .as_ref()
                                .map(|alias| alias.as_str(ast))
                                .unwrap_or_else(|| conformance.trait_name.as_str(ast));
                            Some((
                                machine.name.source_span(),
                                format!("{owner_name}::{}", machine.name.as_str(ast)),
                            ))
                        })
                    }
                    Item::Capability(_)
                    | Item::Const(_)
                    | Item::Data(_)
                    | Item::Domain(_)
                    | Item::Measure(_)
                    | Item::Package(_)
                    | Item::Use(_)
                    | Item::Machine(_)
                    | Item::Trait(_)
                    | Item::TypeAlias(_) => None,
                }
            });
            let (Some((policy_span, policy_suffix)), None) =
                (policy_matches.next(), policy_matches.next())
            else {
                return Err(unavailable(
                    "the generic import's checked calling policy declaration",
                ));
            };
            let file = files
                .file_at(policy_span)
                .filter(|file| files.source_is_selected(file.source_id))
                .ok_or_else(|| unavailable("the generic import's calling policy source file"))?;
            let path = format!(
                "{}::{policy_suffix}",
                file.logical_filename().map_err(unavailable)?
            );
            let nominal = nominal_identity_from_parts(file, &path, exact_toolchain_sources)?;
            if policy.replace(nominal).is_some() {
                return Err(unavailable("one calling policy for the generic import"));
            }
        }
    }
    Ok(policy)
}
