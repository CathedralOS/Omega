// Prepared provider selection attachment and checked-numeric queueing for side-table lowering.

use super::*;

#[allow(dead_code, clippy::too_many_arguments)]
pub(in crate::side_table_lowering) fn attach_prepared_providers(
    entry: MachineId,
    elaboration: &mut Elaboration,
    prepared_provider_selections: &[PreparedProviderSelection],
    conformance_members: &[SideTableLoweredConformanceMember],
    lowered_requirements: &[LoweredRequirement],
    native_services: &[NativeServiceInput<'_>],
    roots: &SideTableLoweredRoots,
    sources: Option<&source_symbol_table::source_inputs::SourceMap>,
    finished_prelude_storage: Option<
        &crate::elaboration::prelude_storage::FinishedPreludeStorageLedger,
    >,
) -> Checked<()> {
    attach_prepared_providers_with_tail(
        entry,
        elaboration,
        prepared_provider_selections,
        conformance_members,
        lowered_requirements,
        native_services,
        roots,
        sources,
        finished_prelude_storage,
        None,
        None,
    )
}

#[allow(clippy::too_many_arguments, clippy::type_complexity)]
pub(in crate::side_table_lowering) fn attach_prepared_providers_with_tail(
    entry: MachineId,
    elaboration: &mut Elaboration,
    prepared_provider_selections: &[PreparedProviderSelection],
    conformance_members: &[SideTableLoweredConformanceMember],
    lowered_requirements: &[LoweredRequirement],
    native_services: &[NativeServiceInput<'_>],
    roots: &SideTableLoweredRoots,
    sources: Option<&source_symbol_table::source_inputs::SourceMap>,
    finished_prelude_storage: Option<
        &crate::elaboration::prelude_storage::FinishedPreludeStorageLedger,
    >,
    frozen_tail: Option<&crate::elaboration::prelude_storage::FrozenTailElaboration>,
    frozen_tail_commit: Option<(
        &prelude_declarations::BuildPreludeDeclarations,
        prelude_declarations::PendingTailPlanRecord,
        Vec<crate::MachineNames>,
        Vec<SideTableCallSite>,
        terminal_psi::TerminalIdentityTable,
        Vec<String>,
    )>,
) -> Checked<()> {
    let param_slices: Vec<Vec<Vec<&str>>> = prepared_provider_selections
        .iter()
        .map(|sel| {
            sel.methods
                .iter()
                .map(|method| method.parameter_types.iter().map(String::as_str).collect())
                .collect()
        })
        .collect();
    let max_boundary_id = elaboration
        .module
        .interfaces
        .boundary_machines
        .iter()
        .map(|row| row.id.get() as usize)
        .max()
        .unwrap_or(0);
    let mut boundary_identity_by_id: Vec<Option<String>> = vec![None; max_boundary_id + 1];
    for row in &elaboration.module.interfaces.boundary_machines {
        if let Some(text) = elaboration.module.identities.text(row.identity) {
            boundary_identity_by_id[row.id.get() as usize] = Some(text.to_owned());
        }
    }
    let mut sorted_members: Vec<&SideTableLoweredConformanceMember> =
        conformance_members.iter().collect();
    sorted_members.sort_unstable_by_key(|member| member.conformance_symbol_id);
    let mut member_spans: arena::FlatFnvMap<u32, (usize, usize)> = arena::FlatFnvMap::new();
    {
        let mut cursor = 0usize;
        while cursor < sorted_members.len() {
            let sym = sorted_members[cursor].conformance_symbol_id;
            let mut end = cursor + 1;
            while end < sorted_members.len() && sorted_members[end].conformance_symbol_id == sym {
                end += 1;
            }
            member_spans.insert(sym, (cursor, end));
            cursor = end;
        }
    }
    let mut req_spans: arena::FlatFnvMap<(u32, u32), (usize, usize)> = arena::FlatFnvMap::new();
    let mut sorted_reqs: Vec<&LoweredRequirement> = lowered_requirements.iter().collect();
    sorted_reqs.sort_unstable_by_key(|row| {
        (
            row.requirement.owner.raw(),
            row.requirement.signature.arena_index(),
            row.requirement.signature.generation(),
        )
    });
    {
        let mut cursor = 0usize;
        while cursor < sorted_reqs.len() {
            let key = (
                sorted_reqs[cursor].requirement.owner.raw(),
                sorted_reqs[cursor].requirement.signature.arena_index(),
            );
            let mut end = cursor + 1;
            while end < sorted_reqs.len()
                && (
                    sorted_reqs[end].requirement.owner.raw(),
                    sorted_reqs[end].requirement.signature.arena_index(),
                ) == key
            {
                end += 1;
            }
            req_spans.insert(key, (cursor, end));
            cursor = end;
        }
    }
    let method_inputs: Vec<Vec<SideTableProviderMethodInput<'_>>> = prepared_provider_selections
        .iter()
        .zip(param_slices.iter())
        .map(|(sel, sel_params)| {
            sel.methods
                .iter()
                .zip(sel_params.iter())
                .flat_map(|(method, params)| {
                    let applied_boundaries: Vec<semantic_vocabulary::BoundaryMachineId> =
                        if !sel.subject_type_args.is_empty() {
                            roots
                                .specialized_boundary_methods
                                .iter()
                                .filter(|entry| {
                                    (entry.requirement == method.requirement
                                        || entry.requirement.signature
                                            == method.requirement.signature)
                                        && entry.type_args.len() >= sel.subject_type_args.len()
                                        && entry.type_args[..sel.subject_type_args.len()]
                                            == sel.subject_type_args[..]
                                        && (sel.subject_type_arg_domains.len()
                                            != sel.subject_type_args.len()
                                            || entry.type_arg_domains.len()
                                                >= sel.subject_type_arg_domains.len()
                                                && entry.type_arg_domains
                                                    [..sel.subject_type_arg_domains.len()]
                                                    == sel.subject_type_arg_domains[..])
                                })
                                .map(|entry| entry.boundary_id)
                                .collect()
                        } else {
                            Vec::new()
                        };
                    let boundary = if !sel.subject_type_args.is_empty() {
                        applied_boundaries.first().copied()
                    } else {
                        req_spans
                            .get((
                                method.requirement.owner.raw(),
                                method.requirement.signature.arena_index(),
                            ))
                            .and_then(|&(start, end)| {
                                sorted_reqs[start..end]
                                    .iter()
                                    .find(|row| row.requirement == method.requirement)
                                    .map(|row| row.boundary)
                            })
                    };
                    let conf_members_slice: &[&SideTableLoweredConformanceMember] = member_spans
                        .get(sel.conformance_symbol_id)
                        .map_or(&[], |&(start, end)| &sorted_members[start..end]);
                    let has_specialized_boundary_members =
                        conf_members_slice.iter().any(|member| {
                            member.requirement.is_some_and(|req| {
                                req == method.requirement
                                    || req.signature == method.requirement.signature
                            }) && member.boundary_id.is_some()
                        });
                    let boundary_identity_by_id = &boundary_identity_by_id;
                    conf_members_slice
                        .iter()
                        .copied()
                        .filter(move |member| {
                            member.requirement.is_some_and(|req| {
                                req == method.requirement
                                    || req.signature == method.requirement.signature
                            }) && (!has_specialized_boundary_members
                                || member.boundary_id.is_some())
                                && (sel.subject_type_args.is_empty()
                                    || member
                                        .boundary_id
                                        .is_none_or(|bid| applied_boundaries.contains(&bid)))
                        })
                        .map(move |member| {
                            let resolved_boundary = member.boundary_id.or(boundary);
                            let requirement_name = if (!sel.subject_type_args.is_empty()
                                || member.boundary_id.is_some())
                                && let Some(bid) = resolved_boundary
                                && let Some(Some(id_text)) =
                                    boundary_identity_by_id.get(bid.get() as usize)
                            {
                                id_text.as_str()
                            } else {
                                method.requirement_name.as_str()
                            };
                            SideTableProviderMethodInput {
                                physical_entry: sel
                                    .physical_entry
                                    .as_ref()
                                    .filter(|entry| entry.method == method.requirement),
                                method_name: method.method_name.as_str(),
                                requirement_owner: method.requirement_owner.as_str(),
                                requirement_name,
                                candidate_machine: member.machine_id,
                                boundary_id: resolved_boundary,
                                parameter_types: params.as_slice(),
                                result_type: method.result_type.as_deref(),
                            }
                        })
                })
                .collect()
        })
        .collect();
    let provider_inputs: Vec<SideTableProviderSelectionInput<'_>> = prepared_provider_selections
        .iter()
        .zip(method_inputs.iter())
        .filter(|(_, methods)| !methods.is_empty())
        .map(|(sel, methods)| SideTableProviderSelectionInput {
            target_name: sel.target_name.as_str(),
            composition_mode: sel.composition_mode,
            schema_name: sel.schema_name.as_str(),
            schema_application: sel.schema_application.as_deref(),
            trait_symbol_id: sel.trait_symbol_id,
            provider_name: sel.provider_name.as_str(),
            provider_application: sel.provider_application.as_deref(),
            conformance_symbol_id: sel.conformance_symbol_id,
            package: sel.package,
            custody: sel.custody,
            selected: sel.selected,
            exported: sel.exported,
            calling_policy: sel
                .selected
                .then(|| roots.policy_machine_for_trait(sel.trait_symbol_id))
                .flatten(),
            calling_origin: roots
                .policy_machines
                .iter()
                .find(|(owner, _, _)| *owner == sel.trait_symbol_id)
                .and_then(|(_, _, origin)| origin.clone()),
            methods: methods.as_slice(),
        })
        .collect();
    let unsupported = |reason| refuse(entry, Construct::Machine, Unserved::Declaration(reason));
    // Storage needs provisional candidates, while policy evidence needs the
    // completed declarations, including the inferred write frames.
    attach_provider_contracts(elaboration, &provider_inputs).map_err(unsupported)?;
    attach_side_table_fixed_image_providers(
        elaboration,
        prepared_provider_selections,
        lowered_requirements,
    );
    let capture_args = frozen_tail_commit
        .as_ref()
        .map(|(_, pending, _, _, pre_id, added_id)| {
            (
                pending.first_machine_id,
                pending.last_machine_id,
                pre_id.clone(),
                added_id.clone(),
            )
        });
    let captured_elab = crate::elaboration::finish_side_table_storage_with_frozen_tail(
        entry,
        elaboration,
        sources,
        finished_prelude_storage,
        frozen_tail,
        capture_args,
    )?;
    if let (Some((snapshot, pending, tail_names, tail_calls, _, _)), Some(frozen_elab)) =
        (frozen_tail_commit, captured_elab)
    {
        snapshot.record_tail_plan(
            pending,
            tail_names,
            tail_calls,
            std::sync::Arc::new(frozen_elab),
        );
    }
    if !roots.policy_machines.is_empty() {
        populate_side_table_proof_scope(
            elaboration,
            semantic_vocabulary::compiler_evaluation::DeclarationCustody::Missing,
            sources.map(|files| (roots, files)),
        );
    }
    // Match the same resolved requirements as attach_native_services. A package
    // may supply only some methods natively, even within a single receiver.
    let native_boundaries: Vec<_> = lowered_requirements
        .iter()
        .filter(|binding| {
            native_services
                .iter()
                .any(|service| service.selected.contains(&binding.requirement))
        })
        .map(|binding| binding.boundary)
        .collect();
    attach_provider_policies(elaboration, &provider_inputs, &native_boundaries)
        .map_err(unsupported)?;
    Ok(())
}

pub(in crate::side_table_lowering) fn attach_side_table_fixed_image_providers(
    elaboration: &mut Elaboration,
    prepared_provider_selections: &[PreparedProviderSelection],
    lowered_requirements: &[LoweredRequirement],
) {
    use application_identity::type_identity::{
        compiler_type_identity,
        encoding::{CoordinateTag, atom, bare, byte_atom, callable_declaration_path, compound},
        vocabulary::{Label, NameForm, OwnerForm},
    };
    use language_core::bundled_files::core_revision;
    use language_core::sealed_intrinsics::FixedImageOperation;
    use semantic_vocabulary::{
        BoundaryCompletion, BoundaryRequirementKind, ExternalBindingIdentity, IntegerType,
        ScalarType,
    };
    use terminal_psi::{
        BoundaryDeclarationRole, BoundaryMachineResult, CheckedBoundaryExecution,
        CheckedMachineDeclaration, ExternalProviderConformance, ExternalProviderOwner,
        NominalDeclarationIdentity, TerminalCallableEnvelope, TerminalCallableTermination,
        TerminalMachineResult, TerminalProviderSelection, TerminalSealedNativeIntrinsic,
    };

    let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
    for sel in prepared_provider_selections {
        if !sel.selected
            || sel.target_name != FixedImageOperation::TARGET
            || sel.schema_name != "ProgramImage"
            || sel.provider_name != "ProgramImageNativeProvider"
        {
            continue;
        }
        let Some(method_decl) = sel
            .methods
            .iter()
            .find(|m| m.requirement_name == "ProgramImage::retained_suffix_start")
        else {
            continue;
        };
        let Some(boundary_id) = lowered_requirements
            .iter()
            .find(|row| row.requirement == method_decl.requirement)
            .map(|row| row.boundary)
        else {
            continue;
        };
        let Some(boundary_index) = elaboration
            .module
            .interfaces
            .boundary_machines
            .iter()
            .position(|row| row.id == boundary_id)
        else {
            continue;
        };

        let service = "ProgramImage";
        let name = "retained_suffix_start";
        let method = "ProgramImage::retained_suffix_start";
        let provider = "ProgramImageNativeProvider";
        let member = "ProgramImageNativeProvider::ProgramImage::retained_suffix_start";
        let revision = core_revision::PROGRAM_IMAGE;
        let exact = |path: &str| {
            compound(
                NameForm::Nominal,
                [
                    byte_atom(OwnerForm::ToolchainSource, &revision),
                    atom(Label::Path, path),
                ],
            )
        };
        let callable = |path: &str| {
            compound(
                CoordinateTag::NamedCallable,
                [
                    atom(
                        CoordinateTag::Path,
                        &compound(
                            NameForm::Nominal,
                            [bare(OwnerForm::Toolchain), atom(Label::Path, path)],
                        ),
                    ),
                    atom(CoordinateTag::Parameters, ""),
                    atom(CoordinateTag::ResultDispatch, ""),
                ],
            )
        };
        let required_callable = callable(method);
        let supplied_callable = callable(member);
        let service_owner_id = identities.intern(&exact(service));
        let method_state_id = identities.intern(&exact(method));
        let required_callable_id = identities.intern(&required_callable);
        let required_semantic_id = identities.intern(&format!(
            "toolchain::{}",
            callable_declaration_path(method, &required_callable)
        ));
        let provider_decl_id = identities.intern(&exact(provider));
        let provider_identity_id =
            identities.intern(&format!("toolchain::conformance({provider})"));
        let member_machine_id = identities.intern(&exact(member));
        let member_state_id = identities.intern(&exact(&format!("{member}::{name}")));
        let supplied_callable_id = identities.intern(&supplied_callable);
        let supplied_semantic_id = identities.intern(&format!(
            "toolchain::{}",
            callable_declaration_path(member, &supplied_callable)
        ));
        let schema_decl_id = identities.intern(&format!("toolchain::{service}"));
        let address_type_id = identities.intern(&compiler_type_identity("address"));

        let service_id = if let Some(existing_id) =
            elaboration.module.interfaces.boundary_machines[boundary_index].owning_service
            && let Some(row) = elaboration
                .module
                .interfaces
                .services
                .iter()
                .find(|row| row.id == existing_id && row.parents.is_empty())
        {
            (row.id, row.identity)
        } else {
            let service_identity = identities.intern(service);
            if let Some(row) = elaboration
                .module
                .interfaces
                .services
                .iter()
                .find(|row| row.identity == service_identity && row.parents.is_empty())
            {
                (row.id, row.identity)
            } else {
                let next_id = semantic_vocabulary::ServiceId::new(
                    (elaboration.module.interfaces.services.len() as u64) + 1,
                )
                .expect("nonzero service id");
                elaboration
                    .module
                    .interfaces
                    .services
                    .push(terminal_psi::ServiceDeclaration {
                        id: next_id,
                        identity: service_identity,
                        parents: Vec::new(),
                    });
                (next_id, service_identity)
            }
        };

        let address = IntegerType::address(64).expect("address64");
        {
            let boundary = &mut elaboration.module.interfaces.boundary_machines[boundary_index];
            boundary.owner = NominalDeclarationIdentity::new(service_owner_id);
            boundary.identity = required_callable_id;
            boundary.owning_service = Some(service_id.0);
            boundary.kind = BoundaryRequirementKind::Trait;
            boundary.role = BoundaryDeclarationRole::Callable;
            boundary.completion = BoundaryCompletion::NormalReturn;
            boundary.result = BoundaryMachineResult::Scalar(ScalarType::Integer(address).into());
            if let Some(declaration) = boundary.declaration.as_mut() {
                declaration.execution = CheckedBoundaryExecution::Provider;
                declaration.method_arguments.clear();
                declaration.source.machine = NominalDeclarationIdentity::new(service_owner_id);
                declaration.source.state = NominalDeclarationIdentity::new(method_state_id);
                declaration.source.semantic_declaration = required_semantic_id;
                declaration.source.callable = required_callable_id;
                declaration.source.parameter_types.clear();
                declaration.source.result_type = address_type_id;
                declaration.source.specialization = None;
                declaration.source.published_may_suspend = false;
                declaration.source.published_may_block = false;
            }
        }

        let contract = side_table_machine_contract_commitment(
            MachineId::new(boundary_id.get()).expect("nonzero machine"),
            member,
            name,
            0,
            false,
            false,
        );
        let realization = CheckedMachineDeclaration {
            crypto_round: None,
            machine: NominalDeclarationIdentity::new(member_machine_id),
            state: NominalDeclarationIdentity::new(member_state_id),
            semantic_declaration: supplied_semantic_id,
            parameter_types: Vec::new(),
            callable: supplied_callable_id,
            result_type: address_type_id,
            contract,
            published_may_suspend: false,
            published_may_block: false,
            specialization: None,
        };
        let owner = ExternalProviderOwner {
            declaration: NominalDeclarationIdentity::new(provider_decl_id),
            identity: provider_identity_id,
            package: None,
        };
        let conformance = ExternalProviderConformance {
            requirement: NominalDeclarationIdentity::new(service_owner_id),
            requirement_identity: required_callable_id,
            requirement_package: None,
            numeric_intrinsic: None,
            sealed_intrinsic: Some(TerminalSealedNativeIntrinsic::FixedImage(
                FixedImageOperation::ProgramImageRetainedSuffixStart,
            )),
            requirement_schema: None,
            target: Some(FixedImageOperation::TARGET.to_owned()),
            realization,
            realization_package: None,
            provider: Some(owner),
            binding: ExternalBindingIdentity::CompilerIntrinsic,
        };
        let header = terminal_check_tables::contracts::CallableHeader {
            parameter_order: Vec::new(),
            scalar_parameters: Vec::new(),
            structural_parameters: Vec::new(),
            result: TerminalMachineResult::Scalar(terminal_psi::ValueDeclaration {
                id: semantic_vocabulary::ValueId::new(1).expect("nonzero result value id"),
                scalar_type: ScalarType::Integer(address),
                qualifications: semantic_vocabulary::ScalarQualificationSetId::ZERO,
            }),
            proof: terminal_psi::MachineContract::empty(
                semantic_vocabulary::ContractId::new(1).expect("nonzero contract"),
            ),
            crash_policy:
                terminal_semantics::calls::callable_refinement::CallableCrashPolicy::Closed,
        };
        let envelope = TerminalCallableEnvelope {
            service_reach: Vec::new(),
            invocations: Vec::new(),
            suspends: false,
            blocks: false,
            termination: TerminalCallableTermination::Terminates {
                premises: Vec::new(),
            },
        };
        if !elaboration
            .external_provider_candidates
            .iter()
            .any(|candidate| candidate.requirement == boundary_id)
        {
            elaboration.external_provider_candidates.push(
                terminal_check_tables::contracts::ExternalProviderCandidate {
                    source: symbols::SymbolHandle::invalid(),
                    state: symbols::SymbolHandle::invalid(),
                    requirement: boundary_id,
                    required: header.clone(),
                    supplied: header,
                    required_envelope: envelope.clone(),
                    supplied_envelope: envelope,
                    conformance,
                    completion: BoundaryCompletion::NormalReturn,
                    native_boundary: None,
                },
            );
        }
        if !elaboration
            .module
            .interfaces
            .service_schemas
            .iter()
            .any(|row| row.declaration == schema_decl_id && row.application == service_id.1)
        {
            let mut surface = service_surface::ServiceSurface::default();
            let trait_name_text = identities.text(service_id.1).unwrap_or(service).to_owned();
            surface.trait_name = surface.identities.intern(&trait_name_text);
            let req_id = surface.identities.intern(&required_callable);
            let res_text = compiler_type_identity("address");
            let result_type_identity = surface.identities.intern(&res_text);
            if let Ok(declared_type_signature) =
                service_surface::declared_type_signature(std::iter::empty::<&str>(), &res_text)
            {
                surface.methods.push(service_surface::ServiceMethod {
                    name: name.to_owned(),
                    requirement_owner: service.to_owned(),
                    requirement_identity: req_id,
                    parameter_count: 0,
                    has_result: true,
                    parameter_type_identities: Vec::new(),
                    result_type_identity,
                    declared_type_signature,
                    terminates_guarantee: true,
                    ..Default::default()
                });
                if let Ok(surface) = native_services::complete_receiver(surface) {
                    elaboration.module.interfaces.service_schemas.push(
                        terminal_psi::TerminalServiceSchema {
                            declaration: schema_decl_id,
                            application: service_id.1,
                            surface: std::sync::Arc::new(surface),
                        },
                    );
                }
            }
        }
        let selection = TerminalProviderSelection {
            target: FixedImageOperation::TARGET.to_owned(),
            composition_mode: semantic_vocabulary::source_selections::CompositionMode::Fused,
            schema_declaration: schema_decl_id,
            schema_application: service_id.1,
            provider_declaration: provider_decl_id,
            provider_identity: provider_identity_id,
            provider_application: None,
            provider_package: None,
            provider_custody:
                semantic_vocabulary::compiler_evaluation::DeclarationCustody::Toolchain,
        };
        if !elaboration
            .module
            .interfaces
            .provider_selections
            .contains(&selection)
        {
            elaboration
                .module
                .interfaces
                .provider_selections
                .push(selection);
        }
    }
    elaboration.module.identities = identities.build();
}

/// Attaches Build-selected `TerminalServiceSchema`, `TerminalProviderSelection`,
/// custom `CallingPolicyRequest`s, and Stage 06 `StaticConformanceQuestion` rows
/// to a side-table [`Elaboration`].
pub fn attach_side_table_provider_selections(
    elaboration: &mut Elaboration,
    selections: &[SideTableProviderSelectionInput<'_>],
) -> Result<(), &'static str> {
    attach_provider_contracts(elaboration, selections)?;
    attach_provider_policies(elaboration, selections, &[])
}

pub(in crate::side_table_lowering) fn queue_checked_numeric(
    context: &SideTableContext<'_>,
    elaboration: &mut Elaboration,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
) -> Result<(), &'static str> {
    use application_identity::type_identity::{
        encoding::{atom, byte_atom, compound},
        vocabulary::{Label, NameForm, OwnerForm},
    };
    use terminal_check_tables::contracts::{
        StaticConformanceQuestion, StaticImplementation, StaticProviderCandidate,
    };
    for row in &context.checked_numeric {
        let Some(boundary_id) = context.boundary_for_symbol(row.requirement) else {
            continue;
        };
        let Some(implementation) = context.machine_for_symbol(row.implementation) else {
            return Err("checked numeric operation has no lowered implementation");
        };
        let boundary = elaboration
            .module
            .boundary_machine(boundary_id)
            .ok_or("numeric boundary disappeared")?;
        let meaning = boundary
            .numeric_intrinsic
            .ok_or("numeric operation has no checked meaning")?;
        let operation = terminal_semantics::numeric_primitives::float_declaration(meaning)?;
        let (required, envelope) = provider_contract(elaboration, boundary_id)?;
        let revision = row
            .expected
            .file
            .core_revision_digest()
            .ok_or("numeric implementation has no Core revision")?;
        let owner = identities.intern(&compound(
            NameForm::Nominal,
            [
                byte_atom(OwnerForm::ToolchainSource, revision),
                atom(Label::Path, row.expected.machine),
            ],
        ));
        let declaration = elaboration
            .module
            .machines
            .iter_mut()
            .find(|machine| machine.id == implementation)
            .and_then(|machine| machine.declaration.as_mut())
            .ok_or("checked numeric machine has no declaration")?;
        declaration.machine = terminal_psi::NominalDeclarationIdentity::new(owner);
        let callable = identities
            .text(declaration.callable)
            .ok_or("checked numeric machine has no callable identity")?;
        elaboration
            .supplied
            .push(terminal_check_tables::program::SuppliedRequirement {
                provider: symbols::SymbolHandle::from_parts(row.implementation, 1),
                requirement: symbols::SymbolHandle::from_parts(row.requirement, 1),
                machine: implementation,
                numeric: Some(row.expected),
            });
        elaboration
            .static_conformances
            .push(StaticConformanceQuestion {
                declaration: symbols::SymbolHandle::from_parts(row.implementation, 1),
                requirement: symbols::SymbolHandle::from_parts(row.requirement, 1),
                application: operation.owner_name.to_owned(),
                implementation: StaticImplementation::Machine(implementation),
                captured_scalars: Vec::new(),
                required,
                envelope,
                provider: Some(StaticProviderCandidate {
                    boundary: boundary_id,
                    declaration: terminal_psi::NominalDeclarationIdentity::new(owner),
                    provider_identity: row.expected.machine.to_owned(),
                    source_requirement: operation.name.to_owned(),
                    source_candidate: callable.to_owned(),
                    package: None,
                }),
            });
    }
    Ok(())
}
