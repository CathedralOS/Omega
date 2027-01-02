// Prepares a `RetainedTerminalArtifact` and `TerminalAuthorityPermissionPolicy`
// from a host-admitted publication and its selected target providers.
//
// `bind_published_application` is the main entry point: it verifies that the
// issued provider demand matches host authorization, runs provider selection
// with a lazily shared `CallAnalysesAccess`, binds any folded scalar entry into
// a target-specific artifact, and delegates to `prepare_published_application`.
// From there, foreign shared libraries resolve each declared export to a lowered
// machine or data object (falling back to a single anchor machine for data-only
// libraries), while executables settle entry calling plans, collect active
// inbound callback and installed-interrupt roots from the synchronous call
// graph, and attach `TerminalApplicationCustody`. `bind_component_export` takes
// a single supplier export through the same `project_root` path, which merges
// component and inbound-callback calling applications, checks package terminal-
// authority permissions, preserves containment on folded copies, and projects
// the `TerminalNativeProposalRequest`.
//
// Scope boundary: this module settles publication roots, entry/export plans,
// calling applications, and permissions into a `RetainedTerminalArtifact`. It
// does not derive per-callable native execution scopes (`native_execution`) or
// lower machine bodies.
use provider_admission::terminal_authority_permissions::admit_package_terminal_authority_permissions;
use target_bound_proposal::settlement::boundary_application_settlement::BoundaryApplicationSettlement;
use target_bound_proposal::{
    NativeProgramEntrySettlement, RetainedTerminalArtifact, TerminalNativeProposalRequest,
};
mod program_entry;
use crate::execution::CallAnalysesAccess;
use crate::provider_selection::select_published_providers_with_analyses;
use crate::{PublishedSelection, SelectedExecution};
use diagnostics::Diagnostic;
use program_entry::PublishedNativeEntry;
use provider_admission::TerminalAuthorityPermissionPolicy;
use provider_correspondence::CompilerIntrinsicPlanProvenance;
use std::sync::Arc;

struct PublishedApplicationInputs<'a, 'module, 'analyses, Publisher> {
    execution: &'a PublishedSelection<Publisher, SelectedExecution>, // Selected providers, target profile, and optional folded artifact.
    package_permissions: Option<&'a declaration_scope::ProductDeclarationScope>, // Optional package-level declaration permissions for calling policies.
    application: target::NativeApplicationMetadata, // Target output metadata (executable vs. foreign shared library).
    optimizations: &'a optimization_core::OptimizationSelections, // Post-terminal optimization selections projected onto the proposal.
    behavior_exclusions: &'a [build_model::behavior_exclusions::PublishedBehaviorExclusion], // Published behavior exclusions forwarded to native admission.
    x86_features: target::X86FeatureSet, // Admitted x86 CPU feature set for code generation.
    x86_disabled_features: target::X86FeatureSet, // Explicitly disabled x86 CPU feature set for code generation.
    aarch64_features: target::Aarch64FeatureSet, // Admitted AArch64 CPU feature set for code generation.
    aarch64_disabled_features: target::Aarch64FeatureSet, // Explicitly disabled AArch64 CPU feature set for code generation.
    x86_scalar_fma_provider: Option<target::AdmittedX86ScalarFmaProvider>, // Optional x86 scalar FMA provider for constant/native alignment.
    shared_analyses: Option<&'analyses CallAnalysesAccess<'module, 'analyses>>, // Lazily computed call analyses shared across selection and entry planning.
    cohort_extra_roots: &'a [semantic_vocabulary::MachineId], // Additional test-cohort entry machines retained alongside the main root.
}

fn prepare_published_application<Publisher>(
    mut inputs: PublishedApplicationInputs<'_, '_, '_, Publisher>,
) -> Result<(RetainedTerminalArtifact, TerminalAuthorityPermissionPolicy), Vec<Diagnostic>> {
    let refuse = |reason: String| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::NativeRefusalKind::TargetBindingInvalid),
        ]
    };
    let execution = inputs.execution;
    let original = execution.published_authorization();
    let artifact = execution
        .effective_artifact(original.shared_artifact())
        .map_err(refuse)?;
    let publication = artifact.publication_metadata().ok_or_else(|| {
        refuse("saved Psi lacks entry declaration owners; recompile it to publish them".into())
    })?;
    let module = artifact.semantic_module();
    let realization = execution.realization();
    let profile = execution
        .target_profile()
        .ok_or_else(|| refuse("saved Psi native selection has no deployment target".into()))?;
    if let Some(shared) = inputs.application.foreign_shared_library.as_mut() {
        let provenance = publication.machine_provenance();
        let target_name = profile.target_name();
        let wasm_provider_exports = if profile.is_wasm() {
            collect_wasm_provider_exports(module, inputs.package_permissions, &refuse)?
        } else {
            Vec::new()
        };
        let native_provider_exports =
            if !profile.is_wasm() && !module.interfaces.provider_exports.is_empty() {
                collect_native_provider_exports(module, profile, &refuse)?
            } else {
                Vec::new()
            };
        let mut export_machines = Vec::with_capacity(
            shared.exports.len() + wasm_provider_exports.len() + native_provider_exports.len(),
        );
        let mut roots = Vec::with_capacity(
            shared.exports.len() + wasm_provider_exports.len() + native_provider_exports.len(),
        );
        let mut seen_machines = arena::IdSet::new();
        let mut register_machine = |export_machines: &mut Vec<semantic_vocabulary::MachineId>,
                                    roots: &mut Vec<terminal_psi::ProofDeclarationId>,
                                    machine_id: semantic_vocabulary::MachineId,
                                    label: &str|
         -> Result<(), Vec<Diagnostic>> {
            if seen_machines.insert(machine_id) {
                export_machines.push(machine_id);
            }
            let root = module
                .scalars
                .scalar_applications
                .proof_scope
                .callable_declaration(terminal_psi::TargetMachineCallable::Machine(machine_id))
                .ok_or_else(|| {
                    refuse(format!(
                        "shared library export `{label}` lacks its checked declaration"
                    ))
                })?;
            roots.push(root);
            Ok(())
        };
        for export in &mut shared.exports {
            let path = export.declaration_path.as_str();
            let matching_data = publication.exported_object(target_name, path);
            let explicit = match &export.target {
                target::ForeignSharedLibraryExportTarget::Function { machine_id } => {
                    Some(*machine_id)
                }
                target::ForeignSharedLibraryExportTarget::Unresolved
                | target::ForeignSharedLibraryExportTarget::Data { .. } => None,
            };
            let matching_machine =
                publication
                    .exported_machine(target_name, path)
                    .filter(|&machine| {
                        !explicit.is_some_and(|expected| machine.get() != expected)
                            && module.machine(machine).is_some()
                    });
            match (matching_data, matching_machine) {
                (Some(data), None) => {
                    let mut relocations = Vec::with_capacity(data.relocations.len());
                    for reloc in &data.relocations {
                        register_machine(
                            &mut export_machines,
                            &mut roots,
                            reloc.target_machine,
                            path,
                        )?;
                        relocations.push(target::ForeignSharedLibraryDataRelocation {
                            offset: reloc.offset,
                            target_machine_id: reloc.target_machine.get(),
                        });
                    }
                    export.target = target::ForeignSharedLibraryExportTarget::Data {
                        bytes: data.bytes.clone(),
                        align: data.align,
                        relocations,
                    };
                }
                (None, Some(machine_id)) => {
                    export.target = target::ForeignSharedLibraryExportTarget::Function {
                        machine_id: machine_id.get(),
                    };
                    register_machine(&mut export_machines, &mut roots, machine_id, path)?;
                }
                (Some(_), Some(_)) => {
                    return Err(refuse(format!(
                        "shared library export `{path}` matches both a lowered machine and a data object for target `{target_name}`"
                    )));
                }
                _ => {
                    return Err(refuse(format!(
                        "shared library export `{path}` did not resolve to one lowered machine or data object for target `{target_name}`"
                    )));
                }
            }
        }
        for provider_export in &wasm_provider_exports {
            let machine_id = semantic_vocabulary::MachineId::new(provider_export.machine_id)
                .ok_or_else(|| {
                    refuse(format!(
                        "provider export `{}` has an invalid machine identity",
                        provider_export.export_name
                    ))
                })?;
            register_machine(
                &mut export_machines,
                &mut roots,
                machine_id,
                &provider_export.export_name,
            )?;
        }
        if !native_provider_exports.is_empty() {
            for provider_export in native_provider_exports {
                let duplicate = shared.exports.iter().any(|existing| {
                    !existing.export_name.is_empty()
                        && existing.export_name == provider_export.export_name
                });
                if duplicate {
                    return Err(refuse(format!(
                        "duplicate shared library export name `{}` between explicit foreign export and `Build::export_provider`",
                        String::from_utf8_lossy(&provider_export.export_name)
                    )));
                }
                let target::ForeignSharedLibraryExportTarget::Function { machine_id } =
                    provider_export.target
                else {
                    return Err(refuse(format!(
                        "native provider export `{}` lost its target machine",
                        provider_export.declaration_path
                    )));
                };
                let machine_id =
                    semantic_vocabulary::MachineId::new(machine_id).ok_or_else(|| {
                        refuse(format!(
                            "native provider export `{}` has an invalid machine identity",
                            provider_export.declaration_path
                        ))
                    })?;
                register_machine(
                    &mut export_machines,
                    &mut roots,
                    machine_id,
                    &provider_export.declaration_path,
                )?;
                shared.exports.push(provider_export);
            }
        }
        // `NativeRootNomination::SharedLibrary` requires at least one root
        // machine to anchor the artifact; for data-only libraries we pick the
        // explicit anchor, or fall back to a zero-param Unit machine / first machine.
        if export_machines.is_empty() && !shared.exports.is_empty() {
            let mut explicit_anchor = None;
            let mut unit_zero_parameter = None;
            for machine in &module.machines {
                if explicit_anchor.is_none()
                    && provenance
                        .exact_name(machine.id)
                        .is_some_and(|name| name == "@foreign-shared-library-data-anchor")
                {
                    explicit_anchor = Some(machine);
                    break;
                }
                if unit_zero_parameter.is_none()
                    && machine.parameters.is_empty()
                    && machine.structural_parameters.is_empty()
                    && machine.result == terminal_psi::TerminalMachineResult::Unit
                {
                    unit_zero_parameter = Some(machine);
                }
            }
            let anchor = explicit_anchor
                .or(unit_zero_parameter)
                .or_else(|| module.machines.first());
            if let Some(machine) = anchor {
                register_machine(
                    &mut export_machines,
                    &mut roots,
                    machine.id,
                    "<data-only-library>",
                )?;
            }
        }
        let (&entry, rest) = export_machines.split_first().ok_or_else(|| {
            refuse(format!(
                "shared library declares no foreign exports for target `{target_name}`"
            ))
        })?;
        if roots.len() > 1 {
            if !roots.is_sorted() {
                roots.sort_unstable();
            }
            roots.dedup();
        }
        inputs.application.wasm_provider_exports = wasm_provider_exports;
        return project_root(
            execution,
            artifact,
            target_bound_proposal::NativeRootNomination::SharedLibrary {
                entry,
                extra_roots: rest.to_vec(),
            },
            roots,
            NativeApplicationSettings {
                application: inputs.application,
                optimizations: inputs.optimizations,
                x86_features: inputs.x86_features,
                x86_disabled_features: inputs.x86_disabled_features,
                aarch64_features: inputs.aarch64_features,
                aarch64_disabled_features: inputs.aarch64_disabled_features,
                x86_scalar_fma_provider: inputs.x86_scalar_fma_provider,
            },
            inputs.behavior_exclusions,
            Vec::new(),
        );
    }
    let local_analyses_slot = std::sync::OnceLock::new();
    let shared_for_module = inputs
        .shared_analyses
        .filter(|shared| shared.for_module(module));
    let local_analyses;
    let selection = PublishedNativeEntry::for_program(artifact, execution)?;
    let requester = publication
        .entry_schema_custody(selection.schema_declaration())
        .map_err(refuse)?;
    let entry = if let Some(shared) = shared_for_module {
        selection.settle_calling_plans_with_analyses(
            requester,
            inputs.package_permissions,
            Some(shared),
        )?
    } else {
        local_analyses = CallAnalysesAccess::deferred(module, &local_analyses_slot);
        selection.settle_calling_plans_with_analyses(
            requester,
            inputs.package_permissions,
            Some(&local_analyses),
        )?
    };
    let mut active_callbacks = Vec::new();
    if !module.interfaces.callback_applications.is_empty()
        || !module
            .interfaces
            .installed_interrupt_registrations
            .is_empty()
    {
        let calls = crate::execution::selected_boundary_implementations(module, realization)?
            .into_iter()
            .map(|body| (body.boundary, body.machine));
        let root = module
            .program_entry_contract(profile.target_name())
            .map_err(refuse)?
            .entry;
        let base_graph = match shared_for_module.and_then(|shared| shared.get().ok()) {
            Some(shared) => Ok(shared.calls()),
            None => match local_analyses_slot
                .get_or_init(|| {
                    terminal_semantics::synchronous_calls::call_analyses(module).map_err(Arc::from)
                })
                .as_ref()
            {
                Ok(shared) => Ok(shared.calls()),
                Err(_) => terminal_semantics::synchronous_calls::SynchronousCallGraph::new(module),
            },
        };
        let closure = base_graph
            .and_then(|graph| graph.with_boundary_calls(calls))
            .and_then(|graph| graph.from_root(root))
            .map_err(refuse)?;
        let mut reached_machines = closure.machines;
        if !reached_machines.is_sorted_by_key(|machine| machine.id) {
            reached_machines.sort_unstable_by_key(|machine| machine.id);
        }
        let active_operation = |owner, identity| {
            let first = reached_machines.partition_point(|machine| machine.id < owner);
            reached_machines[first..]
                .iter()
                .take_while(|machine| machine.id == owner)
                .any(|machine| machine.operation(identity).is_some())
        };
        let mut installed_interrupts = module
            .interfaces
            .installed_interrupt_registrations
            .iter()
            .map(|registration| (registration.machine, registration.operation))
            .collect::<Vec<_>>();
        if installed_interrupts.len() > 1 {
            if !installed_interrupts.is_sorted() {
                installed_interrupts.sort_unstable();
            }
            installed_interrupts.dedup();
        }
        let is_installed_interrupt = |machine, operation| {
            installed_interrupts
                .binary_search(&(machine, operation))
                .is_ok()
        };
        for callback in &module.interfaces.callback_applications {
            if !active_operation(callback.registrar_machine, callback.registrar) {
                continue;
            }
            if is_installed_interrupt(callback.registrar_machine, callback.registrar) {
                // Static interrupt installation helpers (`validate`, `run`,
                // `complete`) are ordinary checked machines rather than inbound
                // foreign callback entries, so they carry `entry_admitted == false`
                // and `boundary == None`.
                active_callbacks.push(terminal_psi::TerminalRootRequest {
                    declaration: terminal_psi::TerminalRootDeclaration::Available(
                        callback.body.clone(),
                    ),
                    name: None,
                    span: None,
                });
                continue;
            }
            if !callback.entry_admitted || callback.boundary.is_none() {
                return Err(refuse(
                    "executable callback and interrupt entries need their canonical composition roots before application preparation".into(),
                ));
            }
            active_callbacks.push(terminal_psi::TerminalRootRequest {
                declaration: terminal_psi::TerminalRootDeclaration::Available(
                    callback.body.clone(),
                ),
                name: None,
                span: None,
            });
        }
        for registration in &module.interfaces.installed_interrupt_registrations {
            if !active_operation(registration.machine, registration.operation) {
                continue;
            }
            for callback in &registration.callbacks {
                if !callback.entry_admitted || callback.boundary.is_none() {
                    return Err(refuse(
                        "executable callback and interrupt entries need their canonical composition roots before application preparation".into(),
                    ));
                }
                active_callbacks.push(terminal_psi::TerminalRootRequest {
                    declaration: terminal_psi::TerminalRootDeclaration::Available(
                        callback.body.clone(),
                    ),
                    name: None,
                    span: None,
                });
            }
        }
    }
    let callback_roots = (!active_callbacks.is_empty()).then(|| {
        terminal_psi::PreparedTerminalRoots::new(
            std::sync::Arc::new(module.identities.clone()),
            active_callbacks,
        )
    });
    let custody = terminal_codec::entry_receipt::application::TerminalApplicationCustody::prepare(
        entry.nominal_root(),
        Some(entry.source_signature().identity().bytes()),
        Some(
            terminal_codec::entry_receipt::application::TerminalCompositionRoots {
                callbacks: callback_roots.as_ref(),
                physical_adapter: entry.physical_adapter(),
            },
        ),
    );
    let application = custody.attach(
        artifact.view().into(),
        Ok(artifact),
        publication.machine_provenance(),
    )?;
    let receipt = application
        .entry_receipt
        .ok_or_else(|| refuse("executable application has no checked entry receipt".into()))?
        .check()?;
    let mut roots = Vec::with_capacity(application.roots.len());
    for root in application.roots {
        let root = root?;
        roots.push(
            module
                .scalars
                .scalar_applications
                .proof_scope
                .callable_declaration(terminal_psi::TargetMachineCallable::Machine(root.machine))
                .ok_or_else(|| {
                    refuse("executable root has no actual checked declaration".into())
                })?,
        );
    }
    for &cohort_machine in inputs.cohort_extra_roots {
        roots.push(
            module
                .scalars
                .scalar_applications
                .proof_scope
                .callable_declaration(terminal_psi::TargetMachineCallable::Machine(cohort_machine))
                .ok_or_else(|| {
                    refuse("cohort test root has no actual checked declaration".into())
                })?,
        );
    }
    if profile.is_wasm() && !module.interfaces.provider_exports.is_empty() {
        let wasm_provider_exports =
            collect_wasm_provider_exports(module, inputs.package_permissions, &refuse)?;
        for provider_export in &wasm_provider_exports {
            let machine_id = semantic_vocabulary::MachineId::new(provider_export.machine_id)
                .ok_or_else(|| {
                    refuse(format!(
                        "provider export `{}` has an invalid machine identity",
                        provider_export.export_name
                    ))
                })?;
            roots.push(
                module
                    .scalars
                    .scalar_applications
                    .proof_scope
                    .callable_declaration(terminal_psi::TargetMachineCallable::Machine(machine_id))
                    .ok_or_else(|| {
                        refuse(format!(
                            "provider export `{}` lacks its checked declaration",
                            provider_export.export_name
                        ))
                    })?,
            );
        }
        inputs.application.wasm_provider_exports = wasm_provider_exports;
    }
    if roots.len() > 1 {
        if !roots.is_sorted() {
            roots.sort_unstable();
        }
        roots.dedup();
    }
    let plans = entry
        .calling_plans()
        .ok_or_else(|| refuse("executable entry lost its paired arrival plans".into()))?;
    let root = target_bound_proposal::NativeRootNomination::Program {
        receipt: &receipt,
        bind_physical_adapter: entry.physical_adapter().is_some(),
        entry: NativeProgramEntrySettlement::new(
            entry.source_signature(),
            Some((
                &plans.semantic_calling_application,
                &plans.physical_calling_application,
                &plans.storage_entry,
            )),
        ),
    };
    project_root(
        execution,
        artifact,
        root,
        roots,
        NativeApplicationSettings {
            application: inputs.application,
            optimizations: inputs.optimizations,
            x86_features: inputs.x86_features,
            x86_disabled_features: inputs.x86_disabled_features,
            aarch64_features: inputs.aarch64_features,
            aarch64_disabled_features: inputs.aarch64_disabled_features,
            x86_scalar_fma_provider: inputs.x86_scalar_fma_provider,
        },
        inputs.behavior_exclusions,
        inputs.cohort_extra_roots.to_vec(),
    )
}

fn collect_wasm_provider_exports(
    module: &terminal_psi::TerminalModule,
    package_permissions: Option<&declaration_scope::ProductDeclarationScope>,
    refuse: &impl Fn(String) -> Vec<Diagnostic>,
) -> Result<Vec<target::WasmProviderExport>, Vec<Diagnostic>> {
    let mut resolved = Vec::new();
    let mut seen_export_names = std::collections::BTreeSet::new();
    for export in &module.interfaces.provider_exports {
        let schema = module
            .service_schema(export.schema_declaration, export.schema_application)
            .map_err(|reason| refuse(format!("invalid provider export schema: {reason}")))?;
        let raw_schema_application = module
            .identities
            .text(export.schema_application)
            .filter(|text| !text.is_empty())
            .ok_or_else(|| {
                refuse("exported provider schema lacks its closed requirement application".into())
            })?;
        let schema_application: std::borrow::Cow<'_, str> =
            if raw_schema_application.starts_with("side_table::service#") {
                let trait_name = schema.surface.identity_text(schema.surface.trait_name);
                if trait_name.is_empty() {
                    return Err(refuse(
                        "exported provider schema lacks its public requirement name".into(),
                    ));
                }
                let args = schema
                    .surface
                    .receiver_applications
                    .first()
                    .map(|root| {
                        root.argument_identities
                            .iter()
                            .map(|&arg| schema.surface.identity_text(arg))
                            .filter(|arg| !arg.is_empty())
                            .collect::<Vec<_>>()
                    })
                    .unwrap_or_default();
                if args.is_empty() {
                    std::borrow::Cow::Borrowed(trait_name)
                } else {
                    std::borrow::Cow::Owned(format!("{trait_name}<{}>", args.join(", ")))
                }
            } else {
                std::borrow::Cow::Borrowed(raw_schema_application)
            };
        let mut machine_by_requirement = std::collections::BTreeMap::new();
        export
            .check_member_contracts(module, |boundary, method| {
                let member = export
                    .members
                    .iter()
                    .find(|entry| entry.boundary == boundary)
                    .ok_or("exported provider member lost its boundary binding")?;
                if machine_by_requirement
                    .insert(method.requirement_identity, member.machine)
                    .is_some()
                {
                    return Err("duplicate exported provider requirement");
                }
                Ok(())
            })
            .map_err(|reason| refuse(format!("invalid provider export: {reason}")))?;
        for method in &schema.surface.methods {
            let Some(&machine_id) = machine_by_requirement.get(&method.requirement_identity) else {
                return Err(refuse(format!(
                    "exported provider `{schema_application}` is missing lowered member `{}`",
                    method.name
                )));
            };
            if module.machine(machine_id).is_none() {
                return Err(refuse(format!(
                    "exported provider `{schema_application}::{}` references an unknown machine",
                    method.name
                )));
            }
            let package_name = method
                .requirement_owner_package_identity
                .or(schema.surface.trait_package_identity)
                .and_then(|package| {
                    package_permissions.and_then(|scope| scope.package_name(package))
                });
            let export_name = target::wasm_provider_export_name(
                package_name,
                schema_application.as_ref(),
                &method.name,
            )
            .map_err(|reason| refuse(reason.to_owned()))?;
            if !seen_export_names.insert(export_name.clone()) {
                return Err(refuse(format!(
                    "duplicate WebAssembly export name `{export_name}`"
                )));
            }
            resolved.push(target::WasmProviderExport {
                export_name,
                machine_id: machine_id.get(),
            });
        }
    }
    Ok(resolved)
}

fn collect_native_provider_exports(
    module: &terminal_psi::TerminalModule,
    profile: target::TargetProfile,
    refuse: &impl Fn(String) -> Vec<Diagnostic>,
) -> Result<Vec<target::ForeignSharedLibraryExportRequest>, Vec<Diagnostic>> {
    let mut resolved = Vec::new();
    let mut seen_export_names: Vec<Vec<u8>> = Vec::new();
    for export in &module.interfaces.provider_exports {
        let schema = module
            .service_schema(export.schema_declaration, export.schema_application)
            .map_err(|reason| refuse(format!("invalid provider export schema: {reason}")))?;
        let schema_declaration = module
            .identities
            .text(export.schema_declaration)
            .filter(|text| !text.is_empty())
            .ok_or_else(|| {
                refuse("exported provider schema lacks its declaration identity".into())
            })?;
        let schema_application = module
            .identities
            .text(export.schema_application)
            .filter(|text| !text.is_empty())
            .ok_or_else(|| {
                refuse("exported provider schema lacks its closed requirement application".into())
            })?;
        let mut machine_by_requirement = Vec::with_capacity(export.members.len());
        export
            .check_member_contracts(module, |boundary, method| {
                let member = export
                    .members
                    .iter()
                    .find(|entry| entry.boundary == boundary)
                    .ok_or("exported provider member lost its boundary binding")?;
                let key = method.requirement_identity;
                if machine_by_requirement
                    .iter()
                    .any(|&(existing_key, _)| existing_key == key)
                {
                    return Err("duplicate exported provider requirement");
                }
                machine_by_requirement.push((key, member.machine));
                Ok(())
            })
            .map_err(|reason| refuse(format!("invalid provider export: {reason}")))?;
        for method in &schema.surface.methods {
            let requirement_key = method.requirement_identity;
            let Some(&(_, machine_id)) = machine_by_requirement
                .iter()
                .find(|&&(key, _)| key == requirement_key)
            else {
                return Err(refuse(format!(
                    "exported provider `{schema_application}` is missing lowered member `{}`",
                    method.name
                )));
            };
            if module.machine(machine_id).is_none() {
                return Err(refuse(format!(
                    "exported provider `{schema_application}::{}` references an unknown machine",
                    method.name
                )));
            }
            let export_name = target::native_provider_export_symbol(
                profile,
                schema_declaration,
                schema_application,
                &method.name,
            )
            .map_err(|reason| refuse(reason.to_owned()))?;
            if seen_export_names
                .iter()
                .any(|existing| existing == &export_name)
            {
                return Err(refuse(format!(
                    "duplicate native provider export symbol `{}`",
                    String::from_utf8_lossy(&export_name)
                )));
            }
            seen_export_names.push(export_name.clone());
            resolved.push(target::ForeignSharedLibraryExportRequest {
                declaration_path: format!("{schema_application}::{}", method.name),
                target: target::ForeignSharedLibraryExportTarget::Function {
                    machine_id: machine_id.get(),
                },
                export_name,
                ordinal: None,
                section: Vec::new(),
            });
        }
    }
    Ok(resolved)
}

fn add_component_calling(
    program: &crate::calling_policy_plans::CallingProgram,
    profile: target::TargetProfile,
    boundary: semantic_vocabulary::BoundaryMachineId,
    calling: &mut Vec<calling_conventions::BoundaryCallingApplication>,
) -> Result<(), Vec<Diagnostic>> {
    let application = crate::calling_policy_plans::component_calling_application(
        program, profile, boundary, calling,
    )
    .map_err(|reason| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::NativeRefusalKind::TargetBindingInvalid),
        ]
    })?;
    if !calling.contains(&application) {
        calling.push(application);
    }
    Ok(())
}

/// Bind a supplier root to its own publication, target providers and crossing ABI.
pub fn bind_component_export<Publisher>(
    execution: &PublishedSelection<Publisher, SelectedExecution>,
    selected: &psi_provider_selections::AdmittedComponentProvider,
    settings: NativeApplicationSettings<'_>,
    exclusions: &[build_model::behavior_exclusions::PublishedBehaviorExclusion],
) -> Result<(RetainedTerminalArtifact, TerminalAuthorityPermissionPolicy), Vec<Diagnostic>> {
    let artifact = execution.published_authorization().shared_artifact();
    if selected.provider() != artifact.view().identity() {
        return Err(vec![
            Diagnostic::error("component export belongs to another supplier publication")
                .with_refusal_kind(diagnostics::NativeRefusalKind::TargetBindingInvalid),
        ]);
    }
    let entry = terminal_psi::TargetMachineCallable::Machine(selected.candidate());
    let root = artifact
        .semantic_module()
        .scalars
        .scalar_applications
        .proof_scope
        .callable_declaration(entry)
        .ok_or_else(|| {
            vec![
                Diagnostic::error("component export lacks its checked declaration")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::TargetBindingInvalid),
            ]
        })?;
    project_root(
        execution,
        artifact,
        target_bound_proposal::NativeRootNomination::Component(selected),
        vec![root],
        settings,
        exclusions,
        Vec::new(),
    )
}

fn project_root<Publisher>(
    execution: &PublishedSelection<Publisher, SelectedExecution>,
    artifact: &Arc<terminal_codec::CanonicalTerminalArtifact>,
    root: target_bound_proposal::NativeRootNomination<'_>,
    roots: Vec<terminal_psi::ProofDeclarationId>,
    settings: NativeApplicationSettings<'_>,
    exclusions: &[build_model::behavior_exclusions::PublishedBehaviorExclusion],
    cohort_extra_roots: Vec<semantic_vocabulary::MachineId>,
) -> Result<(RetainedTerminalArtifact, TerminalAuthorityPermissionPolicy), Vec<Diagnostic>> {
    let refuse = |reason: String| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::NativeRefusalKind::TargetBindingInvalid),
        ]
    };
    let realization = execution.realization();
    let declarations = realization.provider_declarations();
    let original = execution.published_authorization();
    let profile = execution
        .target_profile()
        .ok_or_else(|| refuse("native root has no deployment target".into()))?;
    // A supplier can export one boundary and call others from its body.
    // Resolve both sides against this package's own artifact.
    let imports: Vec<_> = realization
        .component_imports()
        .map(|(_, import)| import.clone())
        .collect();
    let mut calling = realization.calling_applications().to_vec();
    let mut calling_program: Option<crate::calling_policy_plans::CallingProgram> = None;
    if let target_bound_proposal::NativeRootNomination::Component(export) = &root {
        let program = calling_program.get_or_insert_with(|| {
            crate::calling_policy_plans::CallingProgram::new(Arc::clone(artifact))
        });
        add_component_calling(program, profile, export.provider_boundary(), &mut calling)?;
    }
    if matches!(
        root,
        target_bound_proposal::NativeRootNomination::SharedLibrary { .. }
    ) && let Some(shared) = settings.application.foreign_shared_library.as_ref()
    {
        let module = artifact.semantic_module();
        let mut exported_machines: Vec<semantic_vocabulary::MachineId> = Vec::new();
        for export in &shared.exports {
            match &export.target {
                target::ForeignSharedLibraryExportTarget::Function { machine_id } => {
                    if let Some(machine) = semantic_vocabulary::MachineId::new(*machine_id) {
                        exported_machines.push(machine);
                    }
                }
                target::ForeignSharedLibraryExportTarget::Data { relocations, .. } => {
                    for relocation in relocations {
                        if let Some(machine) =
                            semantic_vocabulary::MachineId::new(relocation.target_machine_id)
                        {
                            exported_machines.push(machine);
                        }
                    }
                }
                target::ForeignSharedLibraryExportTarget::Unresolved => {}
            }
        }
        if exported_machines.len() > 1 {
            exported_machines.sort_unstable();
            exported_machines.dedup();
        }
        let mut export_boundaries: Vec<semantic_vocabulary::BoundaryMachineId> = Vec::new();
        for candidate in &module.interfaces.provider_candidates {
            if exported_machines
                .binary_search(&candidate.candidate)
                .is_ok()
                && module.boundary_calling_abi(candidate.boundary).is_ok()
            {
                export_boundaries.push(candidate.boundary);
            }
        }
        if export_boundaries.len() > 1 {
            export_boundaries.sort_unstable();
            export_boundaries.dedup();
        }
        for boundary in export_boundaries {
            let program = calling_program.get_or_insert_with(|| {
                crate::calling_policy_plans::CallingProgram::new(Arc::clone(artifact))
            });
            add_component_calling(program, profile, boundary, &mut calling)?;
        }
    }
    for import in &imports {
        for selected in import.calls() {
            let program = calling_program.get_or_insert_with(|| {
                crate::calling_policy_plans::CallingProgram::new(Arc::clone(artifact))
            });
            add_component_calling(
                program,
                profile,
                selected.receiving_boundary(),
                &mut calling,
            )?;
        }
    }
    let mut calling_positions_by_commitment: Option<Vec<([u8; 32], usize)>> = None;
    for callback in crate::provider_execution_inputs::inbound_entries(artifact.semantic_module()) {
        if let Some(boundary) = callback.boundary {
            let program = calling_program.get_or_insert_with(|| {
                crate::calling_policy_plans::CallingProgram::new(Arc::clone(artifact))
            });
            let application = crate::calling_policy_plans::callback_inbound_calling_application(
                program,
                profile,
                boundary,
                &callback.calling_owner_application,
                &calling,
            )
            .map_err(|reason| {
                vec![
                    Diagnostic::error(reason)
                        .with_refusal_kind(diagnostics::NativeRefusalKind::TargetBindingInvalid),
                ]
            })?;
            let positions = calling_positions_by_commitment.get_or_insert_with(|| {
                let mut table: Vec<([u8; 32], usize)> = calling
                    .iter()
                    .enumerate()
                    .map(|(position, entry)| (entry.commitment, position))
                    .collect();
                if !table.is_sorted_by_key(|&(commitment, _)| commitment) {
                    table.sort_unstable_by_key(|&(commitment, _)| commitment);
                }
                table
            });
            let first =
                positions.partition_point(|&(commitment, _)| commitment < application.commitment);
            let exists = positions[first..]
                .iter()
                .take_while(|&&(commitment, _)| commitment == application.commitment)
                .any(|&(_, position)| calling[position] == application);
            if !exists {
                let position = calling.len();
                let commitment = application.commitment;
                calling.push(application);
                positions.insert(first, (commitment, position));
            }
        }
    }
    let mut provider_proposal = execution
        .provider_proposal(artifact.view(), settings.optimizations.identity())
        .ok_or_else(|| refuse("native root lost its provider proposal".into()))?;
    provider_proposal.application_roots = Some(roots);
    let direct_leaves = realization.direct_boundary_leaves();
    let mut direct_leaf_order = direct_leaves
        .iter()
        .enumerate()
        .map(|(position, leaf)| (leaf.plan.name.as_ref(), position))
        .collect::<Vec<_>>();
    if !direct_leaf_order.is_sorted_by_key(|(name, _)| *name) {
        direct_leaf_order.sort_unstable_by_key(|(name, _)| *name);
    }
    let provenance = declarations
        .iter()
        .zip(realization.row_executions())
        .map(|(declaration, executions)| {
            let first =
                direct_leaf_order.partition_point(|(name, _)| *name < declaration.name.as_ref());
            let schema = direct_leaf_order[first..]
                .iter()
                .take_while(|(name, _)| *name == declaration.name.as_ref())
                .map(|(_, position)| &direct_leaves[*position])
                .find(|leaf| leaf.plan == *declaration)
                .map_or(&declaration.schema, |leaf| &leaf.satisfied_schema);
            CompilerIntrinsicPlanProvenance {
                plan: declaration,
                semantic_schema: schema,
                row_executions: executions,
            }
        })
        .collect();
    let permissions = admit_package_terminal_authority_permissions(
        realization.terminal_authority_permissions().to_vec(),
        realization
            .terminal_authority_permission_identities()
            .clone(),
        "checked package terminal-authority permissions are invalid",
    )?;
    // A plain requirement is supplied by its executed Build locator. Present
    // that checked receipt directly to native admission exactly once.
    let module = artifact.semantic_module();
    let bindings = realization.execution_bindings(module).map_err(refuse)?;
    let native = TerminalNativeProposalRequest {
        evaluated_binding_identities: realization.evaluated_binding_identities(),
        native_bindings: &bindings.native,
        direct_boundary_leaves: bindings.other,
        target_profile: profile,
        target_provider: provider_proposal,
        boundaries: BoundaryApplicationSettlement {
            selected_provider_plans: realization.plans(),
            selected_provider_provenance: provenance,
            calling_applications: calling,
        },
        root,
        imports,
        application: settings.application,
        optimizations: settings.optimizations.project_post_terminal(),
        external_bindings: realization.external_bindings(),
        behavior_exclusions: exclusions,
        package_terminal_authority_permissions: realization
            .terminal_authority_permissions()
            .to_vec(),
        package_terminal_authority_permission_identities: realization
            .terminal_authority_permission_identities()
            .clone(),
        x86_features: settings.x86_features,
        x86_disabled_features: settings.x86_disabled_features,
        aarch64_features: settings.aarch64_features,
        aarch64_disabled_features: settings.aarch64_disabled_features,
        x86_scalar_fma_provider: settings.x86_scalar_fma_provider,
    };
    let authorized = if Arc::ptr_eq(original.shared_artifact(), artifact) {
        original.clone()
    } else if original.is_contained() {
        // Folding a contained program keeps it contained: the folded copy is
        // derived from Psi the host does not trust.
        psi_authorization::admit_contained_interpretation(Arc::clone(artifact))
            .map_err(|reason| refuse(reason.to_string()))?
            .into()
    } else {
        // effective_artifact checked the folded program against this publication.
        let producer = psi_authorization::HostProducerTrust::accept("in-process target folding");
        psi_authorization::authorize_terminal_artifact(Arc::clone(artifact), Some(&producer))
            .map_err(|reason| refuse(reason.to_string()))?
            .into()
    };
    let terminal = RetainedTerminalArtifact::project_with_cohort_entries(
        authorized,
        native,
        cohort_extra_roots,
    )?;
    Ok((terminal, permissions))
}

/// Target application settings used when binding an issued provider demand.
#[derive(Clone)]
pub struct NativeApplicationSettings<'a> {
    pub application: target::NativeApplicationMetadata, // Output kind and export metadata for the target binary.
    pub optimizations: &'a optimization_core::OptimizationSelections, // Optimization selections whose identity joins the provider proposal.
    pub x86_features: target::X86FeatureSet, // Admitted x86 ISA features for this build.
    pub x86_disabled_features: target::X86FeatureSet, // Explicitly disabled x86 ISA features for this build.
    pub aarch64_features: target::Aarch64FeatureSet, // Admitted AArch64 ISA features for this build.
    pub aarch64_disabled_features: target::Aarch64FeatureSet, // Explicitly disabled AArch64 ISA features for this build.
    pub x86_scalar_fma_provider: Option<target::AdmittedX86ScalarFmaProvider>, // Admitted x86 scalar FMA provider, if any.
}

/// Settle one admitted program's entry, permissions and provider plans for its target.
pub(crate) fn bind_published_application<Publisher>(
    authorization: psi_authorization::AdmittedTerminalArtifact,
    demand: provider_demand::IssuedProviderDemand<Publisher>,
    settings: NativeApplicationSettings<'_>,
    components: Vec<(
        semantic_vocabulary::PackageKeyIdentity,
        Arc<component_description::VerifiedComponent>,
    )>,
    behavior_exclusions: &[build_model::behavior_exclusions::PublishedBehaviorExclusion],
    cohort_extra_roots: &[semantic_vocabulary::MachineId],
) -> Result<
    (RetainedTerminalArtifact, TerminalAuthorityPermissionPolicy),
    crate::TargetPreparationError,
> {
    let refuse = |reason: String| {
        crate::TargetPreparationError::from(vec![
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::NativeRefusalKind::TargetBindingInvalid),
        ])
    };
    crate::provider_selection::admit_provider_demand(&authorization, &demand).map_err(|error| {
        vec![
            Diagnostic::error(error.to_string())
                .with_refusal_kind(diagnostics::NativeRefusalKind::NativeInputAdmissionFailed),
        ]
    })?;
    let provider_demand::ProviderDemandInputs::Target { origins, .. } = demand.inputs() else {
        return Err(refuse(
            "native application preparation requires a target-scoped provider demand".into(),
        ));
    };
    let package_permissions = origins.inputs().package_permissions.clone();
    let original_artifact = Arc::clone(authorization.shared_artifact());
    let carried_analyses = demand.take_shared_analyses();
    let (mut execution, reusable_after_select) = {
        let original_analyses_slot = std::sync::OnceLock::new();
        if let Some(carried) = carried_analyses {
            let rebound = terminal_semantics::ModuleAnalyses::from_reusable(
                original_artifact.semantic_module(),
                carried,
                &[],
            )
            .map_err(|error| Arc::from(error.to_string()));
            let _ = original_analyses_slot.set(rebound);
        }
        let execution = {
            let shared_analyses = CallAnalysesAccess::deferred(
                original_artifact.semantic_module(),
                &original_analyses_slot,
            );
            match select_published_providers_with_analyses(
                authorization,
                demand,
                components,
                Some(&shared_analyses),
            ) {
                Ok(execution) => execution,
                Err(crate::TargetPreparationError::IncompleteSupply(row)) => {
                    row.validate_declared_row(&settings)?;
                    return Err(crate::TargetPreparationError::IncompleteSupply(row));
                }
                Err(error) => return Err(error),
            }
        };
        let reusable = original_analyses_slot
            .into_inner()
            .and_then(Result::ok)
            .map(terminal_semantics::ModuleAnalyses::into_reusable);
        (execution, reusable)
    };
    let artifact = Arc::clone(execution.published_authorization().shared_artifact());
    execution
        .bind_folded_entry(&artifact, artifact.published_evidence().map(Arc::as_ref))
        .map_err(refuse)?;
    let effective_artifact = Arc::clone(
        execution
            .effective_artifact(&original_artifact)
            .map_err(refuse)?,
    );
    let (result, reusable_analyses) = {
        let effective_analyses_slot = std::sync::OnceLock::new();
        // Folding changes only the scalar closure. All machine slots and
        // structural declarations still describe the selected program.
        if let Some(carried) = reusable_after_select
            && let Ok(rebound) = terminal_semantics::ModuleAnalyses::from_reusable_immutable(
                effective_artifact.semantic_module(),
                carried,
            )
        {
            let _ = effective_analyses_slot.set(Ok(rebound));
        }
        let result: Result<
            (RetainedTerminalArtifact, TerminalAuthorityPermissionPolicy),
            crate::TargetPreparationError,
        > = {
            let shared_analyses = CallAnalysesAccess::deferred(
                effective_artifact.semantic_module(),
                &effective_analyses_slot,
            );
            prepare_published_application(PublishedApplicationInputs {
                execution: &execution,
                package_permissions: package_permissions.as_ref(),
                application: settings.application,
                optimizations: settings.optimizations,
                behavior_exclusions,
                x86_features: settings.x86_features,
                x86_disabled_features: settings.x86_disabled_features,
                aarch64_features: settings.aarch64_features,
                aarch64_disabled_features: settings.aarch64_disabled_features,
                x86_scalar_fma_provider: settings.x86_scalar_fma_provider,
                shared_analyses: Some(&shared_analyses),
                cohort_extra_roots,
            })
            .map_err(Into::into)
        };
        let reusable_analyses = effective_analyses_slot
            .into_inner()
            .and_then(Result::ok)
            .map(terminal_semantics::ModuleAnalyses::into_reusable);
        (result, reusable_analyses)
    };
    if let Some(reusable) = reusable_analyses {
        if let Ok((terminal, _)) = &result
            && shares_analysis_module(terminal.shared_artifact(), &effective_artifact)
        {
            terminal.store_shared_analyses(reusable);
        } else {
            drop(reusable);
        }
    }
    result
}

// Contained admission can replace the artifact wrapper while retaining the
// exact decoded program to which the analyses were last bound.
fn shares_analysis_module(
    retained: &terminal_codec::CanonicalTerminalArtifact,
    analyzed: &terminal_codec::CanonicalTerminalArtifact,
) -> bool {
    std::ptr::eq(retained.semantic_module(), analyzed.semantic_module())
}

#[cfg(test)]
mod tests {
    use super::shares_analysis_module;
    use std::sync::Arc;
    use terminal_codec::{CanonicalTerminalArtifact, ClosedTerminalModule};

    #[test]
    fn contained_admission_keeps_the_folded_analysis_module() {
        let mut module = terminal_psi::TerminalModule::declarations();
        let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
        let requirement = identities.intern("provider");
        module.identities = identities.build();
        let original = CanonicalTerminalArtifact::from_checked_output(
            ClosedTerminalModule::new(module).unwrap(),
            None,
        )
        .unwrap();
        let analyses = terminal_semantics::ModuleAnalyses::new(original.semantic_module()).unwrap();
        assert!(analyses.has_no_dynamic_calls());
        let target: Arc<str> = "linux_x86_64".into();
        let folded = crate::folded_entry::FoldedTargetProgram::close(
            &original,
            None,
            terminal_psi::FoldedConstantClosure {
                target: Some(target.clone()),
                dependencies: vec![terminal_psi::FoldedConstantDependency {
                    target,
                    requirement,
                    plan: [1; 32],
                    candidate: None,
                }],
            },
        )
        .unwrap();
        let effective = folded.artifact();
        let rebound = terminal_semantics::ModuleAnalyses::from_reusable_immutable(
            effective.semantic_module(),
            analyses.into_reusable(),
        )
        .unwrap();
        assert!(rebound.into_reusable().has_no_dynamic_calls());
        let contained =
            psi_authorization::admit_contained_interpretation(effective.clone()).unwrap();
        assert!(!std::ptr::eq(contained.artifact(), effective.as_ref()));
        assert!(shares_analysis_module(contained.artifact(), effective));
        assert!(!shares_analysis_module(contained.artifact(), &original));
    }
}
