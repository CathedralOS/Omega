// Stage 00 entry points: elaborates `ExtractedSideTableBodies` into
// `LoweredSideTableBodies`, finishes storage and post-storage passes into
// `SideTableLoweredOutput`, and lowers `ExtractedDeclarationForm`s into
// `GenericForms` with zero frontend crate dependencies.

use super::*;
use crate::elaboration::prelude_storage::FinishedPreludeStorageLedger;

/// Frontend-free options for [`finish_extracted_side_table_bodies`].
#[derive(Clone, Copy, Default)]
pub struct SideTableFinishExtractedOptions<'a> {
    pub sources: Option<&'a SourceOriginMap>,
    pub prelude_ledger: Option<&'a FinishedPreludeStorageLedger>,
}

/// Frontend-free inputs required by [`finish_lowered_side_table_compilation`].
#[derive(Clone, Copy, Default)]
pub struct SideTableFinishRequest<'a> {
    pub sources: Option<&'a SourceOriginMap>,
    pub prelude_ledger: Option<&'a FinishedPreludeStorageLedger>,
}

/// Elaborates [`ExtractedSideTableBodies`] into canonical Terminal Psi
/// (`TerminalModule` + `CheckTables`) and finishes envelopes, services,
/// and provider roots with zero frontend table references.
pub fn finish_extracted_side_table_bodies(
    extracted: ExtractedSideTableBodies,
    options: SideTableFinishExtractedOptions<'_>,
) -> Checked<LoweredSideTableBodies> {
    let ExtractedSideTableBodies {
        context: mut detached,
        mut pre_extracted,
        has_prelude_snapshot,
        mut bodies,
        mut signatures,
        mut declarations,
        binder_crash_relaxations,
        record_declarations,
        projected_record_invocations,
        written_callback_binders,
        names,
        domains,
        mathematics,
        wasm_members,
        provider_selections,
        native_selected_requirements,
        collected_calls,
        scratch_stats,
        program_entry_present,
        entry,
        publication,
        frozen_tail_hit,
        pending_tail_range,
        captured_tail_names,
        captured_tail_calls,
    } = extracted;
    let SideTableFinishExtractedOptions {
        sources,
        prelude_ledger,
    } = options;

    let mut captured_tail_identities: Option<(
        terminal_psi::TerminalIdentityTable,
        Vec<std::sync::Arc<str>>,
    )> = None;
    let mut elaboration = crate::elaboration::lower_side_table_program(
        &mut bodies,
        &mut signatures,
        crate::elaboration::SideTableProgramOptions {
            entry: program_entry_present.then_some(entry),
            declarations: &mut declarations,
            domains: &detached.scalar_applications,
            theorems: &detached.theorem_parameters,
            records: Some(&detached.records),
            binder_crash_relaxations: Some(&binder_crash_relaxations),
            callables: Some(&detached.callables),
            boundaries: Some(&detached.boundaries),
            field_openings: Some(&detached.field_openings),
            schemas: &detached.package_schemas,
            nominal: &detached.nominal,
            issued_domains: &domains,
            build_selections: &detached.build_selections,
            record_declarations: &record_declarations,
            publication,
            prelude_ledger,
            frozen_tail: frozen_tail_hit.as_deref(),
            capture_tail: pending_tail_range.map(|(first_machine_id, last_machine_id)| {
                (
                    first_machine_id,
                    last_machine_id,
                    &mut captured_tail_identities,
                )
            }),
            ..Default::default()
        },
    )?;

    drop(bodies);
    drop(record_declarations);
    drop(declarations);
    drop(binder_crash_relaxations);
    elaboration.names = names;
    for group in detached.clause_calls.chunk_by(|a, b| a.0 == b.0) {
        let machine_id = group[0].0;
        if let Some(machine) = elaboration.module.machine(machine_id) {
            elaboration.clause_applications.push(
                terminal_check_tables::program::ClauseApplications {
                    diagnostic: machine_id,
                    inputs: machine.parameters.clone(),
                    places: machine.structural_parameters.clone(),
                    result: machine.result.clone(),
                    calls: group.iter().map(|(_, call)| call.clone()).collect(),
                },
            );
        }
    }

    let activation_steps = layouts_and_theorems::publish_layouts_and_theorems(
        &mut detached,
        &mut pre_extracted,
        entry,
        publication,
        &mut elaboration,
    )?;
    let identities = std::mem::take(&mut elaboration.module.identities).into_builder();
    let (machine_envelopes, callback_plans) = envelopes_and_reach::publish_envelopes_and_reach(
        &detached,
        &mut pre_extracted,
        &projected_record_invocations,
        &written_callback_binders,
        &signatures,
        &activation_steps,
        &mut elaboration,
    )?;
    drop(projected_record_invocations);
    drop(activation_steps);
    services_and_primitives::publish_services_and_primitives(
        &detached,
        &pre_extracted,
        entry,
        &signatures,
        &domains,
        identities,
        machine_envelopes,
        &mut elaboration,
    )?;
    drop(signatures);
    drop(domains);

    let installed = interrupt_helpers::publish(&pre_extracted.interrupts, &mut elaboration.module)
        .map_err(|reason| Unserved::Machine(reason).at_machine(entry))?;
    interrupt_helpers::publish_interrupt_disposals(
        &pre_extracted.interrupts,
        &mut elaboration.module,
    );
    let pre_roots = pre_extracted.provider_roots;
    let mut post_storage_sources = pre_extracted.post_storage_sources;
    post_storage_sources.native_callbacks.retain(|row| {
        let callback = &row.callback;
        callback.native_ordinal.is_some()
            || installed.iter().any(|entry| {
                entry.registrar_boundary == callback.registrar_boundary
                    && entry.static_machine_ordinal == callback.static_machine_ordinal
            })
    });
    for callback in &installed {
        if let Some(span) = callback.body_span {
            for row in detached
                .lowered_requirements
                .iter_mut()
                .filter(|row| row.boundary == callback.registrar_boundary)
            {
                row.callbacks
                    .push((callback.generic_formal_ordinal as usize, span));
            }
        }
    }

    if let Some(files) = sources {
        elaboration.boundary_files = pre_roots
            .boundary_sources
            .iter()
            .filter_map(|&(boundary, source)| {
                let file = files.get(source)?;
                if file.origin.is_toolchain() {
                    return None;
                }
                Some((boundary, Box::from(file.logical_filename.as_deref()?)))
            })
            .collect();
    }

    let mut roots = SideTableLoweredRoots {
        service_aliases: detached.service_aliases.clone(),
        private_helpers: pre_roots.private_helpers,
        service_owners: detached.service_owners,
        indexed_helpers: pre_roots.indexed_helpers,
        erased_private_machines: std::mem::take(&mut detached.erased_private_machines),
        specializations: Vec::new(),
        machines: pre_roots.extra_root_machines,
        policy_machines: pre_roots.policy_machines,
        machine_sources: pre_roots.machine_sources,
        boundary_sources: pre_roots.boundary_sources,
        specialized_boundary_operands: pre_roots.specialized_boundary_operands,
        native_callbacks: pre_roots.native_callbacks,
        specialized_boundary_methods: detached.specialized_boundary_methods.clone(),
    };
    let frozen_tail_commit = pending_tail_range.and_then(|(first_machine_id, last_machine_id)| {
        if !has_prelude_snapshot {
            return None;
        }
        let (pre_identities, added_identities) = captured_tail_identities.take()?;
        if captured_tail_names.len()
            != (last_machine_id.get() - first_machine_id.get() + 1) as usize
        {
            return None;
        }
        Some(OwnedFrozenTailCommit {
            first_machine_id,
            last_machine_id,
            tail_names: captured_tail_names,
            tail_calls: captured_tail_calls,
            pre_identities,
            added_identities,
        })
    });
    let (mut policy_selections, native_boundaries) = prepare_provider_contracts(
        entry,
        &mut elaboration,
        PreparedProviderInputs {
            selections: &provider_selections,
            conformance_members: &pre_roots.conformance_members,
            lowered_requirements: &detached.lowered_requirements,
            native_selected_requirements: &native_selected_requirements,
            roots: &roots,
        },
    )?;
    // An installed entry needs its receiver's checked policy and the same
    // conformance proof as a direct callback. It has no runtime parameter.
    let unsupported = |reason| Unserved::Declaration(reason).at_machine(entry);
    for callback in &installed {
        let boundary = callback.inbound_boundary;
        if policy_selections
            .iter()
            .any(|sel| sel.selected && sel.methods.iter().any(|m| m.boundary_id == Some(boundary)))
        {
            continue;
        }
        let (_, policy, origin) = roots
            .policy_machines
            .iter()
            .find(|(owner, _, _)| *owner == callback.inbound_trait_symbol)
            .ok_or_else(|| unsupported("installed entry requires its receiver's calling policy"))?;
        let package = roots
            .boundary_source(boundary)
            .and_then(|id| sources?.get(id))
            .and_then(|file| file.package_identity);
        let requirement = elaboration
            .module
            .boundary_machine(boundary)
            .and_then(|row| elaboration.module.identities.text(row.identity))
            .ok_or_else(|| unsupported("installed entry lost its requirement"))?;
        policy_selections.push(OwnedProviderPolicySelection {
            calling_origin: origin.clone(),
            composition_mode: semantic_vocabulary::source_selections::CompositionMode::Fused,
            schema_name: callback.inbound_owner_name.clone(),
            schema_application: None,
            package,
            calling_policy: Some(*policy),
            selected: true,
            exported: false,
            methods: vec![OwnedProviderPolicyMethod {
                boundary_id: Some(boundary),
                requirement_owner: callback.inbound_owner_name.clone(),
                requirement_name: requirement.into(),
                physical_entry: None,
            }],
        });
    }
    let post_storage = assemble_post_storage(
        post_storage_sources,
        &callback_plans,
        wasm_members,
        provider_selections,
        std::mem::take(&mut detached.callback_dependencies),
        policy_selections,
        native_boundaries,
    );
    roots.specializations = detached.spec_to_machine;
    let lowered_requirements = detached.lowered_requirements;
    Ok(LoweredSideTableBodies {
        entry,
        has_entry_specialization: pre_roots.has_entry_specialization,
        publication,
        elaboration,
        mathematics,
        extra_roots: roots,
        requirements: lowered_requirements,
        calls: collected_calls,
        scratch_stats,
        post_storage,
        frozen_tail_hit,
        frozen_tail_commit,
    })
}

/// Finishes storage elaboration, provider policies, WebAssembly providers,
/// native/static callback conformances, and closed-reach applications over
/// [`LoweredSideTableBodies`] with zero frontend table references.
pub fn finish_lowered_side_table_compilation(
    bodies: LoweredSideTableBodies,
    request: SideTableFinishRequest<'_>,
) -> Checked<SideTableLoweredOutput> {
    let LoweredSideTableBodies {
        entry,
        has_entry_specialization,
        publication,
        mut elaboration,
        mathematics,
        extra_roots,
        requirements,
        calls,
        scratch_stats,
        post_storage,
        frozen_tail_hit,
        frozen_tail_commit,
    } = bodies;
    let SideTableFinishRequest {
        sources,
        prelude_ledger,
    } = request;

    let capture_tail =
        frozen_tail_commit
            .as_ref()
            .map(|commit| crate::elaboration::TailStorageCapture {
                first_machine_id: commit.first_machine_id,
                last_machine_id: commit.last_machine_id,
                pre_identities: &commit.pre_identities,
                added_identities: &commit.added_identities,
            });
    let captured_elab = crate::elaboration::finish_side_table_storage(
        entry,
        &mut elaboration,
        crate::elaboration::FinishSideTableStorageOptions {
            sources,
            prelude_ledger,
            frozen_tail: frozen_tail_hit.as_deref(),
            capture_tail,
        },
    )?;
    let captured_frozen_tail = match (frozen_tail_commit, captured_elab) {
        (Some(commit), Some(frozen_elab)) => Some(CapturedFrozenTail {
            first_machine_id: commit.first_machine_id,
            last_machine_id: commit.last_machine_id,
            names: commit.tail_names,
            calls: commit.tail_calls,
            elaboration: std::sync::Arc::new(frozen_elab),
        }),
        _ => None,
    };
    apply_post_storage(entry, &mut elaboration, post_storage, &extra_roots, sources)?;
    elaboration.private_helpers = extra_roots
        .private_helpers
        .iter()
        .copied()
        .filter(|machine| *machine != entry || !has_entry_specialization)
        .collect();
    if publication == terminal_codec::TerminalPublication::Invocation
        && let Some(files) = sources
    {
        populate_side_table_proof_scope(
            &mut elaboration,
            semantic_vocabulary::compiler_evaluation::DeclarationCustody::UnownedUser,
            Some((&extra_roots, files)),
        );
    }
    Ok(SideTableLoweredOutput {
        elaboration,
        mathematics,
        extra_roots,
        requirements,
        calls,
        scratch_stats,
        captured_frozen_tail,
    })
}

/// Lowers frontend-extracted declaration checking forms (`ExtractedDeclarationForm`)
/// into canonical `GenericForms` via `lower_side_table_program` and
/// `finish_side_table_storage`.
pub fn lower_extracted_declaration_forms(
    extracted_forms: Vec<ExtractedDeclarationForm>,
) -> Checked<Vec<terminal_check_tables::compilation::GenericForms>> {
    let mut lowered_forms = Vec::with_capacity(extracted_forms.len());
    for item in extracted_forms {
        match item {
            ExtractedDeclarationForm::Ready(ready) => lowered_forms.push(ready),
            ExtractedDeclarationForm::Program(program) => {
                let ExtractedDeclarationFormProgram {
                    template,
                    name,
                    entry_id,
                    entry,
                    mut bodies,
                    mut signatures,
                    mut declarations,
                    domains,
                    records,
                    requirements,
                    callables,
                    nominal,
                    layout_observations,
                    publish_layout_observations,
                    attach_single_declaration,
                    callback_invocations_override,
                    service_names,
                    applied_operations,
                    populate_open_template_envelopes,
                    value_parameters,
                    names,
                    clause_calls,
                    callback_bound_violations,
                    boundary_display_names,
                    propagate_errors,
                } = *program;

                let elab_result = crate::elaboration::lower_side_table_program(
                    &mut bodies,
                    &mut signatures,
                    crate::elaboration::SideTableProgramOptions {
                        entry,
                        declarations: &mut declarations,
                        domains: &domains,
                        records: records.as_ref(),
                        requirements: &requirements,
                        callables: callables.as_ref(),
                        nominal: &nominal,
                        ..Default::default()
                    },
                );
                let mut elaboration = match elab_result {
                    Ok(elaboration) => elaboration,
                    Err(refusal) if propagate_errors => return Err(refusal),
                    Err(_) => continue,
                };
                let storage_result = crate::elaboration::finish_side_table_storage(
                    entry_id,
                    &mut elaboration,
                    crate::elaboration::FinishSideTableStorageOptions::default(),
                );
                if let Err(refusal) = storage_result {
                    if propagate_errors {
                        return Err(refusal);
                    }
                    continue;
                }
                if publish_layout_observations
                    && !publish_layout_observation_scalar_applications(
                        &layout_observations,
                        &mut elaboration.module,
                    )
                {
                    continue;
                }
                if !service_names.is_empty() {
                    let mut svc_identities =
                        std::mem::take(&mut elaboration.module.identities).into_builder();
                    for (svc_id, svc_name) in service_names {
                        let identity = svc_identities.intern(&svc_name);
                        elaboration.module.interfaces.services.push(
                            terminal_psi::ServiceDeclaration {
                                id: svc_id,
                                identity,
                                parents: Vec::new(),
                            },
                        );
                    }
                    elaboration.module.identities = svc_identities.build();
                }
                if !applied_operations.is_empty()
                    && let Some(owner_tables) = elaboration.tables.machines.get_mut(entry_id)
                {
                    owner_tables.applied_operations.extend(applied_operations);
                }
                if let Some((machine_name, state_name)) = attach_single_declaration {
                    attach_single_form_declaration_and_envelope(
                        &mut elaboration,
                        entry_id,
                        &machine_name,
                        &state_name,
                    );
                }
                if let Some(callback_invocations) = callback_invocations_override
                    && let Some(Some(machine_envelope)) = elaboration
                        .module
                        .execution
                        .callables
                        .machine_envelopes
                        .first_mut()
                {
                    machine_envelope.envelope.invocations = callback_invocations;
                }
                if populate_open_template_envelopes {
                    let mut envelopes = Vec::with_capacity(elaboration.module.machines.len());
                    for machine in &elaboration.module.machines {
                        let termination = if machine.contract.termination
                            == semantic_vocabulary::Termination::Terminates
                        {
                            terminal_psi::TerminalCallableTermination::Terminates {
                                premises: Vec::new(),
                            }
                        } else {
                            terminal_psi::TerminalCallableTermination::NotGuaranteed
                        };
                        envelopes.push(Some(terminal_psi::TerminalMachineEnvelope {
                            machine: machine.id,
                            envelope: terminal_psi::TerminalCallableEnvelope {
                                service_reach: machine.published_service_ceiling.clone(),
                                invocations: machine
                                    .published_synchronous_entries
                                    .iter()
                                    .copied()
                                    .map(terminal_psi::TerminalCallableInvocation::Service)
                                    .collect(),
                                suspends: machine.published_may_suspend,
                                blocks: machine.published_may_block,
                                termination,
                            },
                        }));
                    }
                    elaboration.module.execution.callables.machine_envelopes = envelopes;
                }
                if let Some(value_parameters) = value_parameters {
                    elaboration.value_parameters = value_parameters;
                }
                elaboration.names = names;
                for group in clause_calls.chunk_by(|a, b| a.0 == b.0) {
                    let machine_id = group[0].0;
                    if let Some(machine) = elaboration.module.machine(machine_id) {
                        elaboration.clause_applications.push(
                            terminal_check_tables::program::ClauseApplications {
                                diagnostic: machine_id,
                                inputs: machine.parameters.clone(),
                                places: machine.structural_parameters.clone(),
                                result: machine.result.clone(),
                                calls: group.iter().map(|(_, call)| call.clone()).collect(),
                            },
                        );
                    }
                }
                if !callback_bound_violations.is_empty() {
                    elaboration.callback_bound_violations = callback_bound_violations
                        .into_iter()
                        .map(|(machine, span, message)| {
                            (machine, span, Box::from(message.as_ref()))
                        })
                        .collect();
                }
                if !boundary_display_names.is_empty() {
                    elaboration.boundary_display_names = boundary_display_names
                        .into_iter()
                        .map(|(id, display_name)| (id, Box::from(display_name.as_ref())))
                        .collect();
                    elaboration
                        .boundary_display_names
                        .sort_unstable_by_key(|(id, _)| *id);
                }
                lowered_forms.push(terminal_check_tables::compilation::GenericForms {
                    template,
                    name,
                    forms: Ok(vec![elaboration]),
                    applies: Some(Vec::new()),
                });
            }
        }
    }
    Ok(lowered_forms)
}
