// Role: implements `RetainedTerminalArtifact::project` and `project_with_cohort_entries`, executing all Stage 01 provider, callback, entry-table, and root-admission joins.

use super::{
    TerminalNativeBodyProposal, TerminalNativeBoundaryApplications, TerminalNativeOccurrences,
    TerminalNativeProviders, TerminalNativeRealizationProposal,
};
use diagnostics::Diagnostic;

pub enum NativeRootNomination<'input> {
    Program {
        receipt: &'input psi_publication_records::CheckedProgramEntryTerminalReceipt,
        entry: crate::NativeProgramEntrySettlement<'input>,
        bind_physical_adapter: bool,
    },
    Component(&'input psi_provider_selections::AdmittedComponentProvider),
    SharedLibrary {
        entry: semantic_vocabulary::MachineId,
        extra_roots: Vec<semantic_vocabulary::MachineId>,
    },
}

pub struct TerminalNativeProposalRequest<'input> {
    pub evaluated_binding_identities: &'input terminal_psi::TerminalIdentityTable,
    pub native_bindings: &'input [native_binding_admission::NativeBindingInput<'input>],
    pub direct_boundary_leaves: Vec<&'input direct_boundary_bindings::DirectBoundaryLeaf>,
    pub target_profile: target::TargetProfile,
    pub boundaries: crate::BoundaryApplicationSettlement<'input>,
    pub target_provider: target_provider_admission::TerminalTargetProviderProposal,
    pub root: NativeRootNomination<'input>,
    pub imports: Vec<crate::ComponentImport>,
    pub application: target::NativeApplicationMetadata,
    pub optimizations: optimization_selections::PostTerminalOptimizationSelectionProjection,
    pub external_bindings: &'input [calling_conventions::ExternalBindingRow],
    pub behavior_exclusions:
        &'input [build_model::behavior_exclusions::PublishedBehaviorExclusion],
    pub package_terminal_authority_permissions:
        Vec<build_providers::acceptance::ServiceTerminalAuthorityPermission>,
    pub package_terminal_authority_permission_identities: terminal_psi::TerminalIdentityTable,
    pub x86_features: target::X86FeatureSet,
    pub x86_disabled_features: target::X86FeatureSet,
    pub aarch64_features: target::Aarch64FeatureSet,
    pub aarch64_disabled_features: target::Aarch64FeatureSet,
    pub x86_scalar_fma_provider: Option<target::AdmittedX86ScalarFmaProvider>,
}

impl super::RetainedTerminalArtifact {
    /// Bind the entry, target and providers to the authorized program they describe.
    pub fn project(
        authorization: psi_authorization::AdmittedTerminalArtifact,
        request: TerminalNativeProposalRequest<'_>,
    ) -> Result<Self, Vec<Diagnostic>> {
        Self::project_with_cohort_entries(authorization, request, Vec::new())
    }

    pub fn project_with_cohort_entries(
        authorization: psi_authorization::AdmittedTerminalArtifact,
        request: TerminalNativeProposalRequest<'_>,
        cohort_extra_roots: Vec<semantic_vocabulary::MachineId>,
    ) -> Result<Self, Vec<Diagnostic>> {
        let artifact = authorization.shared_artifact();
        let target_profile = request.target_profile;
        let mut body = project_terminal_native_body(artifact, target_profile, &request)?;
        let root =
            match request.root {
                NativeRootNomination::Program {
                    receipt,
                    entry,
                    bind_physical_adapter,
                } => {
                    if entry.source().target_slot().owner != target_profile {
                        return Err(vec![Diagnostic::error(
                        "Terminal native proposal target, profile, and ProgramEntry disagree",
                    ).with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid)]);
                    }
                    let mut entry =
                        crate::validate_native_program_entry_settlement(
                            artifact,
                            receipt,
                            entry.with_checked_entry(receipt),
                            target_profile.native_target(),
                        )
                        .map_err(|error| {
                            vec![Diagnostic::error(format!(
                        "Terminal native proposal ProgramEntry settlement failed: {error}"
                    )).with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid)]
                        })?;
                    if bind_physical_adapter {
                        entry
                            .bind_physical_adapter(
                                artifact,
                                &body.providers.selection,
                                &body.providers.checked_adapters,
                            )
                            .map_err(|error| {
                                vec![Diagnostic::error(error).with_refusal_kind(
                                    diagnostics::NativeRefusalKind::NativeProposalInvalid,
                                )]
                            })?;
                    }
                    target_bound_program::NativeRoot::Program(entry)
                }
                NativeRootNomination::Component(export) => {
                    target_bound_program::NativeRoot::Component {
                        target: target_profile,
                        export: export.clone(),
                    }
                }
                NativeRootNomination::SharedLibrary { entry, extra_roots } => {
                    target_bound_program::NativeRoot::SharedLibrary {
                        target: target_profile,
                        entry,
                        extra_roots,
                    }
                }
            };
        let entry_table_suppliers =
            collect_entry_table_suppliers(artifact.semantic_module(), &root, &request.application);
        body.providers.native_bindings = body
            .providers
            .native_bindings
            .with_entry_table_suppliers(entry_table_suppliers);
        let provider_export_roots = if matches!(root, target_bound_program::NativeRoot::Program(_))
        {
            request
                .application
                .wasm_provider_exports
                .iter()
                .map(|export| {
                    semantic_vocabulary::MachineId::new(export.machine_id).ok_or_else(|| {
                        vec![
                            Diagnostic::error(format!(
                                "WebAssembly provider export `{}` has an invalid machine identity",
                                export.export_name
                            ))
                            .with_refusal_kind(
                                diagnostics::NativeRefusalKind::NativeProposalInvalid,
                            ),
                        ]
                    })
                })
                .collect::<Result<Vec<_>, _>>()?
        } else {
            Vec::new()
        };
        let scope_source = target_bound_program::NativeScopeSource::admit(
            &authorization,
            root,
            body.providers.selection.clone(),
            body.providers.checked_adapters.clone(),
            body.occurrences.callbacks.clone(),
            body.providers.native_bindings.identity_digest(),
            &body.providers.intrinsic_executions,
        )?
        .with_cohort_extra_roots(&authorization, cohort_extra_roots)?
        .with_provider_export_roots(&authorization, provider_export_roots)?;
        let mut permissions = request.package_terminal_authority_permissions;
        let identities = request.package_terminal_authority_permission_identities;
        if permissions.len() > 1 {
            permissions.sort_by(|left, right| {
                left.service_schema()
                    .as_bytes()
                    .cmp(right.service_schema().as_bytes())
                    .then_with(|| {
                        identities
                            .text(left.requirement_identity())
                            .cmp(&identities.text(right.requirement_identity()))
                    })
            });
        }
        Ok(Self {
            artifact: authorization,
            native_realization_proposal: TerminalNativeRealizationProposal {
                imports: request.imports,
                target_provider: request.target_provider,
                application: request.application,
                scope_source: std::sync::Arc::new(scope_source),
                post_terminal_optimizations: request.optimizations,
                providers: body.providers,
                occurrences: body.occurrences,
                boundary_applications: body.boundary_applications,
                package_terminal_authority_permissions: permissions,
                package_terminal_authority_permission_identities: identities,
                behavior_exclusions: body.behavior_exclusions,
            },
            shared_analyses: super::OffloadedSharedAnalyses(std::sync::Mutex::new(None)),
        })
    }
}

fn collect_entry_table_suppliers(
    module: &terminal_psi::TerminalModule,
    root: &target_bound_program::NativeRoot,
    application: &target::NativeApplicationMetadata,
) -> Vec<native_binding_admission::EntryTableSupplier> {
    let mut suppliers = Vec::new();
    match root {
        target_bound_program::NativeRoot::Program(entry) => {
            suppliers.push(
                native_binding_admission::EntryTableSupplier::PhysicalEntry {
                    machine: entry.checked_entry().terminal_entry(),
                    boundary: None,
                },
            );
            if let (Some(adapter), Some(calling)) = (
                entry.physical_adapter(),
                entry.physical_calling_application(),
            ) {
                let machine = adapter.machine();
                let mut matches = module
                    .interfaces
                    .provider_candidates
                    .iter()
                    .filter(|candidate| {
                        candidate.candidate == machine
                            && module
                                .calling_abi_identity(candidate.boundary)
                                .ok()
                                .as_ref()
                                == Some(&calling.abi)
                    })
                    .map(|candidate| candidate.boundary);
                if let (Some(boundary), None) = (matches.next(), matches.next()) {
                    suppliers.push(
                        native_binding_admission::EntryTableSupplier::PhysicalEntry {
                            machine,
                            boundary: Some(boundary),
                        },
                    );
                }
            }
        }
        target_bound_program::NativeRoot::Component { .. } => {
            // Component provider exports are verified directly from
            // `module.interfaces.provider_exports` inside native-binding admission.
        }
        target_bound_program::NativeRoot::SharedLibrary { .. } => {
            if let Some(shared) = application.foreign_shared_library.as_ref() {
                for export in &shared.exports {
                    match &export.target {
                        target::ForeignSharedLibraryExportTarget::Function { machine_id } => {
                            if let Some(machine) = semantic_vocabulary::MachineId::new(*machine_id)
                            {
                                suppliers.push(
                                    native_binding_admission::EntryTableSupplier::ForeignExport {
                                        machine,
                                    },
                                );
                            }
                        }
                        target::ForeignSharedLibraryExportTarget::Data { relocations, .. } => {
                            for reloc in relocations {
                                if let Some(machine) =
                                    semantic_vocabulary::MachineId::new(reloc.target_machine_id)
                                {
                                    suppliers.push(
                                        native_binding_admission::EntryTableSupplier::ForeignExport {
                                            machine,
                                        },
                                    );
                                }
                            }
                        }
                        target::ForeignSharedLibraryExportTarget::Unresolved => {}
                    }
                }
            }
        }
    }
    suppliers
}

fn project_terminal_native_body(
    artifact: &std::sync::Arc<terminal_codec::CanonicalTerminalArtifact>,
    target_profile: target::TargetProfile,
    request: &TerminalNativeProposalRequest<'_>,
) -> Result<TerminalNativeBodyProposal, Vec<Diagnostic>> {
    let terminal_module = artifact.semantic_module();
    let selected = target_provider_admission::close_checked_provider_specializations(
        request.boundaries.selected_provider_plans.clone(),
        terminal_module,
    )
    .map_err(|message| {
        vec![
            Diagnostic::error(message)
                .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
        ]
    })?;
    let direct_boundary_leaves =
        bind_direct_boundary_leaves(terminal_module, &request.direct_boundary_leaves)?;
    let checked_adapters = crate::component_inputs::local_adapters(
        artifact.view(),
        target_profile,
        &selected,
        &request.imports,
    )
    .and_then(|adapters| adapters.with_direct_checked_adapters(&direct_boundary_leaves))
    .map_err(|reason| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
        ]
    })?;
    provider_admission::validate_external_provider_owners(terminal_module, &selected).map_err(
        |message| {
            vec![
                Diagnostic::error(message)
                    .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
            ]
        },
    )?;
    if selected.plans().len() != request.boundaries.selected_provider_provenance.len() {
        return Err(vec![
            Diagnostic::error("native proposal lost selected intrinsic plan custody")
                .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
        ]);
    }
    let intrinsic_executions = selected
        .plans()
        .iter()
        .zip(&request.boundaries.selected_provider_provenance)
        .map(|(plan, retained)| {
            if plan != retained.plan
                || plan.rows.len() != retained.row_executions.len()
                || plan.rows.len() != plan.row_numeric_realizations.len()
            {
                return Err(vec![
                    Diagnostic::error("native proposal has mismatched intrinsic row custody")
                        .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
                ]);
            }
            // The plan owns external declaration custody; only reviewed
            // execution meanings are additional provenance.
            Ok(retained.row_executions.to_vec())
        })
        .collect::<Result<Vec<_>, _>>()?;
    let native_bindings = native_binding_admission::RetainedNativeBindings::retain(
        request.native_bindings,
    )
    .map_err(|reason| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
        ]
    })?;
    let callback_placements = crate::settle_native_callback_placements(
        terminal_module,
        &selected,
        &native_bindings,
        &request.boundaries.calling_applications,
    )
    .map_err(|reason| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
        ]
    })?;
    let mut callback_occurrences = project_callback_occurrences(
        &callback_placements,
        artifact,
        &selected,
        &native_bindings,
        checked_adapters.rows(),
    )?;
    let callback_arguments = provider_admission::project_native_callback_arguments(
        terminal_module,
        &callback_placements,
        &callback_occurrences,
    )?;
    let registrar_occurrences = callback_occurrences
        .iter()
        .map(|occurrence| {
            let callback = terminal_module
                .callback_application(occurrence.application_index())
                .ok_or_else(|| {
                    vec![
                        Diagnostic::error("callback occurrence lost its canonical application")
                            .with_refusal_kind(
                                diagnostics::NativeRefusalKind::NativeProposalInvalid,
                            ),
                    ]
                })?;
            Ok(crate::CallbackRegistrarOccurrence {
                placement_index: occurrence.placement_index(),
                registrar_machine: callback.registrar_machine,
                terminal_operation: occurrence.terminal_operation(),
            })
        })
        .collect::<Result<Vec<_>, Vec<Diagnostic>>>()?;
    let external_binding_rows = crate::settle_callback_registrar_imports(
        terminal_module,
        &selected,
        &callback_placements,
        registrar_occurrences.into_iter(),
        &request.boundaries.calling_applications,
        request.external_bindings,
    )
    .map_err(|message| {
        vec![
            Diagnostic::error(message)
                .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
        ]
    })?;
    let installed_placements =
        crate::settlement::callback_settlement::settle_installed_callback_placements(
            terminal_module,
            target_profile,
            &request.boundaries.calling_applications,
        )
        .map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
            ]
        })?;
    let mut installed_interrupts = Vec::with_capacity(installed_placements.len());
    for (ordinal, placement) in installed_placements.into_iter().enumerate() {
        // Offset installed-interrupt placement indices past ordinary callback
        // placements so `MachineFunctionIdentity::callback_thunk` stays unique
        // across both tables.
        let placement_index = callback_placements
            .len()
            .checked_add(ordinal)
            .ok_or_else(|| {
                vec![
                    Diagnostic::error("installed callback placement index overflow")
                        .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
                ]
            })?;
        let occurrence = callback_occurrence(placement_index, &placement, artifact)?;
        let owner = terminal_module
            .callback_application(occurrence.application_index())
            .ok_or_else(|| {
                vec![
                    Diagnostic::error("installed entry lost its exact callback occurrence")
                        .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
                ]
            })?
            .registrar_machine;
        installed_interrupts.push(crate::InstalledInterruptNativeEntryProposal {
            machine: owner,
            operation: occurrence.terminal_operation(),
            placement_index,
            callback_function: occurrence.callback_thunk_identity(),
            placement,
        });
        callback_occurrences.push(occurrence);
    }
    provider_correspondence::callbacks::validate_callback_thunk_joins(
        artifact.view(),
        &callback_occurrences,
    )
    .map_err(|message| {
        vec![
            Diagnostic::error(message)
                .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
        ]
    })?;
    Ok(TerminalNativeBodyProposal {
        providers: TerminalNativeProviders {
            native_bindings,
            direct_boundary_leaves,
            selection: std::sync::Arc::new(selected),
            checked_adapters,
            external_bindings: external_binding_rows,
            intrinsic_executions,
            x86_features: request.x86_features,
            x86_disabled_features: request.x86_disabled_features,
            aarch64_features: request.aarch64_features,
            aarch64_disabled_features: request.aarch64_disabled_features,
            x86_scalar_fma: request.x86_scalar_fma_provider,
        },
        occurrences: TerminalNativeOccurrences {
            callbacks: callback_occurrences.into(),
            installed_interrupts,
            callback_arguments,
        },
        boundary_applications: TerminalNativeBoundaryApplications {
            calling: request.boundaries.calling_applications.clone(),
        },
        behavior_exclusions: native_behavior_exclusions::authored_behavior_exclusion_set_in(
            request.behavior_exclusions,
            terminal_module,
        )?,
    })
}

fn bind_direct_boundary_leaves(
    module: &terminal_psi::TerminalModule,
    candidates: &[&direct_boundary_bindings::DirectBoundaryLeaf],
) -> Result<Vec<direct_boundary_bindings::DirectBoundaryLeaf>, Vec<Diagnostic>> {
    let mut bound = Vec::new();
    for candidate in candidates {
        let mut leaf = (*candidate).clone();
        if !leaf.bind_to_terminal(module).map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
            ]
        })? {
            continue;
        }
        bound.push(leaf);
    }
    Ok(bound)
}

fn project_callback_occurrences(
    callback_placements: &[provider_correspondence::callbacks::NativeCallbackPlacement],
    artifact: &std::sync::Arc<terminal_codec::CanonicalTerminalArtifact>,
    selected: &build_providers::selections::SelectedProviderPlanFacts,
    native_bindings: &native_binding_admission::RetainedNativeBindings,
    checked_adapters: &[crate::SelectedProviderAdapter],
) -> Result<Vec<crate::TerminalCallbackOccurrenceProposal>, Vec<Diagnostic>> {
    let caller = artifact.view();
    let module = caller.module();
    if module.interfaces.callback_applications.is_empty() && callback_placements.is_empty() {
        return Ok(Vec::new());
    }
    let mut application_indices = callback_placements
        .iter()
        .map(|placement| placement.application_index)
        .collect::<Vec<_>>();
    if application_indices.len() > 1 {
        application_indices.sort_unstable();
    }
    if !module.interfaces.callback_applications.is_empty() {
        let operations =
            crate::settlement::callback_settlement::CallbackTerminalOperations::from_module(
                module
                    .interfaces
                    .callback_applications
                    .iter()
                    .map(|application| (application.registrar_machine, application.registrar)),
                module,
            );
        for application in &module.interfaces.callback_applications {
            let first = application_indices.partition_point(|application_index| {
                *application_index < application.application_index
            });
            let last = first
                + application_indices[first..].partition_point(|application_index| {
                    *application_index <= application.application_index
                });
            let operation = operations
                .find((application.registrar_machine, application.registrar))
                .map_err(|_| {
                    vec![
                        Diagnostic::error(
                            "callback application has no unique canonical registrar operation",
                        )
                        .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
                    ]
                })?;
            let terminal_psi::OperationKind::BoundaryCall { boundary, .. } = operation.kind else {
                return Err(vec![
                    Diagnostic::error("callback application registrar is not a boundary operation")
                        .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
                ]);
            };
            let declaration = module.boundary_machine(boundary).ok_or_else(|| {
                vec![
                    Diagnostic::error("callback registrar has no exact boundary declaration")
                        .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
                ]
            })?;
            let requirement = module
                .identities
                .text(declaration.identity)
                .ok_or_else(|| {
                    vec![
                        Diagnostic::error("callback registrar has no exact boundary identity")
                            .with_refusal_kind(
                                diagnostics::NativeRefusalKind::NativeProposalInvalid,
                            ),
                    ]
                })?;
            let Some((plan_index, row)) = selected.selected_requirement_coordinate(requirement)
            else {
                if native_bindings
                    .rows
                    .iter()
                    .any(|row| row.boundary == boundary)
                {
                    if last - first != 1 {
                        return Err(vec![
                            Diagnostic::error(
                                "Terminal callback application has no unique checked placement",
                            )
                            .with_refusal_kind(
                                diagnostics::NativeRefusalKind::NativeProposalInvalid,
                            ),
                        ]);
                    }
                    continue;
                }
                if last != first {
                    return Err(vec![
                        Diagnostic::error(
                            "unselected callback registrar retained a native placement",
                        )
                        .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
                    ]);
                }
                continue;
            };
            if let build_providers::plans::ProviderBinding::CheckedAdapter {
                machine_identity,
                ..
            } = &row.binding
            {
                let plan = &selected.plans()[plan_index];
                let machine = selected
                    .specialized_requirement_row(requirement)
                    .map_or_else(
                        || plan.identity_text(*machine_identity),
                        |specialization| {
                            selected
                                .identities()
                                .text(specialization.machine_identity)
                                .unwrap_or_default()
                        },
                    );
                if machine.is_empty() {
                    return Err(vec![
                        Diagnostic::error(
                            "ordinary callback forwarding has no exact selected machine identity",
                        )
                        .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
                    ]);
                }
                let plan_digest = selected.plan_digests()[plan_index];
                let mut adapters = checked_adapters.iter().filter(|adapter| {
                    adapter.requirement_identity.as_ref() == requirement
                        && adapter.selected_requirement_identity.as_ref()
                            == plan.identities.text(row.requirement_identity)
                        && adapter.provider_plan_digest == plan_digest
                        && adapter.machine_identity.as_ref() == machine
                });
                if adapters.next().is_none() || adapters.next().is_some() || last != first {
                    return Err(vec![Diagnostic::error(
                    "ordinary callback forwarding lacks its exact selected checked body or retains a native registrar placement",
                ).with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid)]);
                }
                continue;
            }
            if last - first != 1 {
                return Err(vec![
                    Diagnostic::error(
                        "Terminal callback application has no unique checked placement",
                    )
                    .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
                ]);
            }
        }
    }
    let occurrences = callback_placements
        .iter()
        .enumerate()
        .map(|(placement_index, placement)| {
            callback_occurrence(placement_index, placement, artifact)
        })
        .collect::<Result<Vec<_>, Vec<Diagnostic>>>()?;
    Ok(occurrences)
}

fn callback_occurrence(
    placement_index: usize,
    placement: &provider_correspondence::callbacks::NativeCallbackPlacement,
    artifact: &std::sync::Arc<terminal_codec::CanonicalTerminalArtifact>,
) -> Result<crate::TerminalCallbackOccurrenceProposal, Vec<Diagnostic>> {
    let caller = artifact.view();
    let module = caller.module();
    let application = module
        .callback_application(placement.application_index)
        .ok_or_else(|| {
            vec![
                Diagnostic::error(format!(
                    "callback placement {placement_index} has no Terminal application",
                ))
                .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
            ]
        })?;
    if application.static_machine_ordinal != placement.static_machine_ordinal
        || application.requirement != placement.canonical_requirement_overload
        || application.body.contract != placement.contract_commitment
    {
        return Err(vec![
            Diagnostic::error("callback placement disagrees with its checked Terminal application")
                .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
        ]);
    }
    let callback_thunk_identity = function_identity::MachineFunctionIdentity::callback_thunk(
        caller.identity(),
        placement_index,
    )
    .ok_or_else(|| {
        vec![Diagnostic::error(format!(
            "callback placement {placement_index} cannot derive one valid callback-thunk identity",
        )).with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid)]
    })?;
    let callback_thunk_artifact = crate::TerminalCallbackThunkArtifact::for_application(
        std::sync::Arc::clone(artifact),
        placement.application_index,
    )
    .map_err(|reason| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
        ]
    })?;
    Ok(crate::TerminalCallbackOccurrenceProposal::new(
        placement_index,
        placement.application_index,
        application.registrar,
        callback_thunk_identity,
        callback_thunk_artifact,
        placement.boundary_entry_plan.clone(),
        placement.entry_parameters.clone(),
    ))
}
