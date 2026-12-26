// Final provider selection attachment, lowered roots assembly, native callback
// conformance queueing, and closed-reach specialization publication.

use super::*;

pub(super) struct ProviderRootsConfig<'a> {
    pub(super) input: SideTableLoweringInput<'a>,
    pub(super) sources: Option<&'a source_symbol_table::source_inputs::SourceMap>,
    pub(super) target: SideTableTarget<'a>,
    pub(super) extra_root_symbols: &'a [u32],
    pub(super) calling_policy_specs: &'a [SideTableCallingPolicySpec],
    pub(super) prepared_provider_selections: &'a [PreparedProviderSelection],
    pub(super) publication: terminal_codec::TerminalPublication,
    pub(super) entry: MachineId,
    pub(super) prelude_reuse: BuildPreludeLoweringReuse<'a>,
    pub(super) matched_prelude_declarations:
        Option<&'a prelude_declarations::BuildPreludeDeclarations>,
    pub(super) frozen_tail_hit: Option<std::sync::Arc<prelude_declarations::FrozenPreludeTail>>,
}

pub(super) type TailCapture = (
    Option<prelude_declarations::PendingTailPlanRecord>,
    Vec<crate::MachineNames>,
    Vec<SideTableCallSite>,
    Option<(
        terminal_psi::TerminalIdentityTable,
        Vec<std::sync::Arc<str>>,
    )>,
);

pub(super) fn finalize_provider_roots(
    config: ProviderRootsConfig<'_>,
    mut context: SideTableContext<'_>,
    mut elaboration: Elaboration,
    callback_plans: std::collections::VecDeque<CallbackPlan>,
    wasm_members: Vec<wasm_providers::Member>,
    collected_calls: Vec<SideTableCallSite>,
    tail_capture: TailCapture,
) -> Checked<(
    Elaboration,
    Vec<SideTableCallSite>,
    SideTableLoweredRoots,
    Vec<LoweredRequirement>,
)> {
    let ProviderRootsConfig {
        input,
        sources,
        target,
        extra_root_symbols,
        calling_policy_specs,
        prepared_provider_selections,
        publication,
        entry,
        prelude_reuse,
        matched_prelude_declarations,
        frozen_tail_hit,
    } = config;
    let (
        mut pending_tail_plan,
        captured_tail_names,
        captured_tail_calls,
        mut captured_tail_identities,
    ) = tail_capture;

    // Write frames and suspension crossings are published unconditionally
    // inside `attach_prepared_providers` -> `finish_side_table_storage` once
    // storage planning and claim publication complete.
    let extra_root_machines: Vec<(u32, MachineId)> = extra_root_symbols
        .iter()
        .copied()
        .filter_map(|symbol_id| {
            let source = context.machine_source_for_symbol(symbol_id)?;
            context
                .plans_for_source(source)
                .find(|plan| plan.state_index == 0)
                .map(|plan| (symbol_id, plan.machine_id))
        })
        .collect();

    let policy_machines: Vec<(
        u32,
        MachineId,
        Option<terminal_check_tables::program::CallingOrigin>,
    )> = calling_policy_specs
        .iter()
        .filter_map(|spec| {
            let source = context.machine_source_for_symbol(spec.policy_member_symbol.raw())?;
            let specialized = context.plans_for_source(source).find(|plan| {
                plan.state_index == 0
                    && plan.synthetic_spec.is_some_and(|spec_index| {
                        context
                            .synthetic_conformance_specs
                            .get(spec_index)
                            .is_some_and(|synth| {
                                synth.calling_policy_owner_trait == Some(spec.owner_trait_symbol)
                            })
                    })
            });
            let matched = specialized.or_else(|| {
                context
                    .plans_for_source(source)
                    .find(|plan| plan.state_index == 0)
            })?;
            Some((
                spec.owner_trait_symbol,
                matched.machine_id,
                sources.and_then(|files| spec.origin(files)),
            ))
        })
        .collect();

    let mut machine_sources: arena::IdTable<MachineId, _> = arena::IdTable::default();
    if sources.is_some() || !extra_root_machines.is_empty() || !policy_machines.is_empty() {
        for plan in &context.machine_plans {
            let source = context
                .machine_decl(plan.source)
                .map(|declaration| declaration.name.source_span().source_id);
            let stored = machine_sources.push(source);
            if stored != plan.machine_id {
                return Err(refuse(
                    entry,
                    Construct::Machine,
                    Unserved::Machine("policy declaration source order"),
                ));
            }
        }
    }
    let boundary_sources: Vec<(
        semantic_vocabulary::BoundaryMachineId,
        source_text::SourceId,
    )> = context
        .lowered_requirements
        .iter()
        .map(|row| {
            let source_id = context
                .syntax
                .items
                .state_signature(row.requirement.signature)
                .name
                .source_span()
                .source_id;
            (row.boundary, source_id)
        })
        .collect();
    if let Some(files) = sources {
        elaboration.boundary_files = boundary_sources
            .iter()
            .filter_map(|&(boundary, source)| {
                let file = files.get(source)?;
                if file.origin.is_toolchain() {
                    return None;
                }
                Some((boundary, file.logical_filename().ok()?.into_boxed_str()))
            })
            .collect();
    }

    let mut conformance_members: Vec<SideTableLoweredConformanceMember> = context
        .machine_plans
        .iter()
        .filter(|plan| plan.state_index == 0)
        .filter_map(|plan| {
            let conformance_item = plan.source.conformance()?;
            let conformance_symbol = context
                .resolved
                .item_symbol(context.dense_index, conformance_item)?;
            let method_name = context
                .machine_decl(plan.source)?
                .name
                .as_str(context.syntax);
            let requirement = match plan.source {
                context::MachineSource::ConformanceMember { member_index, .. } => context
                    .boundary_requirement_for_member(
                        conformance_item,
                        conformance_symbol.raw(),
                        member_index,
                        method_name,
                    ),
                context::MachineSource::Item(_) | context::MachineSource::TraitDefault { .. } => {
                    context.boundary_requirement(conformance_item, method_name)
                }
            };
            if plan.synthetic_spec.is_some_and(|spec_index| {
                context
                    .synthetic_conformance_specs
                    .get(spec_index)
                    .is_some_and(|spec| !spec.symbolic_const_params.is_empty())
            }) {
                return None;
            }
            let boundary_id = plan.synthetic_spec.and_then(|spec_index| {
                context
                    .synthetic_conformance_specs
                    .get(spec_index)
                    .and_then(|spec| spec.boundary_id)
            });
            Some(SideTableLoweredConformanceMember {
                conformance_symbol_id: conformance_symbol.raw(),
                requirement,
                machine_id: plan.machine_id,
                boundary_id,
            })
        })
        .collect();

    for method in &context.selected_provider_methods {
        let mut added_specialized = false;
        for plan in context.plans_for_source(context::MachineSource::Item(method.implementation)) {
            if plan.state_index == 0
                && let Some(spec_index) = plan.synthetic_spec
                && let Some(spec) = context.synthetic_conformance_specs.get(spec_index)
                && spec.symbolic_const_params.is_empty()
                && let Some(boundary_id) = spec.boundary_id
            {
                conformance_members.push(SideTableLoweredConformanceMember {
                    conformance_symbol_id: method.conformance.raw(),
                    requirement: Some(method.requirement),
                    machine_id: plan.machine_id,
                    boundary_id: Some(boundary_id),
                });
                added_specialized = true;
            }
        }
        // Unreached defaults have no machine in this Product.
        if !added_specialized
            && let Some(machine_id) = context.machine_for_item_handle(method.implementation)
        {
            conformance_members.push(SideTableLoweredConformanceMember {
                conformance_symbol_id: method.conformance.raw(),
                requirement: Some(method.requirement),
                machine_id,
                boundary_id: None,
            });
        }
    }

    for sel in context.prepared_provider_selections {
        if sel.member_overrides.is_empty() {
            continue;
        }
        for (method_name, target_sym) in &sel.member_overrides {
            let Some(source) = context.machine_source_for_symbol(*target_sym) else {
                continue;
            };
            let Some(machine_id) = context
                .plans_for_source(source)
                .find_map(|plan| (plan.state_index == 0).then_some(plan.machine_id))
            else {
                continue;
            };
            for method in &sel.methods {
                if method.method_name == *method_name {
                    conformance_members.push(SideTableLoweredConformanceMember {
                        conformance_symbol_id: sel.conformance_symbol_id,
                        requirement: Some(method.requirement),
                        machine_id,
                        boundary_id: None,
                    });
                }
            }
        }
    }

    let specialized_boundary_operands = context
        .specialized_boundary_methods
        .iter()
        .filter_map(|method| {
            let operands = boundary_method_operands(
                &context.typed.type_pool,
                &method.type_args,
                &method.const_overrides,
            )?
            .into_iter()
            .map(|(kind, text)| (kind, std::sync::Arc::from(text)))
            .collect();
            Some((method.boundary_id, operands))
        })
        .collect();

    let mut native_callbacks = Vec::new();
    for method in &context.specialized_boundary_methods {
        let state_sig = context
            .syntax
            .items
            .state_signature(method.requirement.signature);
        if state_sig.native_callback_parameters.is_empty() {
            continue;
        }
        let (registrar_owner_name, trait_param_count) = context
            .item_for_symbol(method.requirement.owner.raw())
            .and_then(|item| match context.syntax.items.item(item) {
                syntax_trees::item::Item::Trait(trait_def) => Some((
                    trait_def.name.as_str(context.syntax).to_owned(),
                    trait_def.type_parameters.len(),
                )),
                _ => None,
            })
            .unwrap_or_else(|| (String::new(), 0));
        let mut static_machine_ordinal = 0u32;
        for (method_param_index, parameter) in context
            .syntax
            .items
            .type_parameters(state_sig.type_parameters)
            .iter()
            .enumerate()
        {
            let binder_name = parameter.name.as_str(context.syntax);
            let inbound_member_symbol = match parameter.kind {
                syntax_trees::item::TypeParameterKind::Const { type_reference } => context
                    .resolved
                    .type_symbol(context.dense_index, type_reference)
                    .filter(|symbol| context.resolved.trait_method(*symbol).is_some()),
                syntax_trees::item::TypeParameterKind::Machine {
                    contract: Some(syntax_trees::item::MachineParameterContract::Nominal { .. }),
                } => context
                    .resolved
                    .parameter_symbol(parameter.name.source_span())
                    .and_then(|param_symbol| {
                        context
                            .resolved
                            .nominal_contracts
                            .iter()
                            .find(|&&(candidate, _)| candidate == param_symbol)
                            .map(|&(_, target)| target)
                    }),
                _ => None,
            };
            let Some(inbound_member_symbol) = inbound_member_symbol else {
                continue;
            };
            let ordinal = static_machine_ordinal;
            static_machine_ordinal = static_machine_ordinal.saturating_add(1);
            let Some(native_callback) = state_sig
                .native_callback_parameters
                .iter()
                .find(|candidate| candidate.binder.as_str(context.syntax) == binder_name)
            else {
                continue;
            };
            let Some(inbound_boundary) = context.boundary_for_symbol(inbound_member_symbol.raw())
            else {
                continue;
            };
            let Some((inbound_trait_symbol, inbound_owner_name, inbound_method_name)) = context
                .syntax
                .root_item_handles()
                .iter()
                .find_map(|&item_handle| {
                    let syntax_trees::item::Item::Trait(trait_def) =
                        context.syntax.items.item(item_handle)
                    else {
                        return None;
                    };
                    let owner_sym = context
                        .resolved
                        .item_symbol(context.dense_index, item_handle)?;
                    let sig_handle = context
                        .syntax
                        .items
                        .state_signatures(trait_def.machines)
                        .iter()
                        .copied()
                        .find(|&sig| {
                            context.resolved.boundary_member(sig) == Some(inbound_member_symbol)
                        })?;
                    let method_name = context
                        .syntax
                        .items
                        .state_signature(sig_handle)
                        .name
                        .as_str(context.syntax)
                        .to_owned();
                    Some((
                        owner_sym.raw(),
                        trait_def.name.as_str(context.syntax).to_owned(),
                        method_name,
                    ))
                })
            else {
                continue;
            };
            let arg_slot = trait_param_count + method_param_index;
            let Some(&raw_arg) = method.type_args.get(arg_slot) else {
                continue;
            };
            let Some(body_machine) = context.callback_machine(raw_arg, &method.type_args) else {
                continue;
            };
            let binder_id = semantic_vocabulary::nominal_callback_binder_id(
                &registrar_owner_name,
                ordinal,
                binder_name,
            );
            let body_span = context
                .machine_plan(body_machine)
                .filter(|plan| plan.state_index == 0)
                .and_then(|plan| context.machine_decl(plan.source))
                .map(|decl| decl.name.source_span());
            native_callbacks.push(context::LoweredNativeCallback {
                registrar_boundary: method.boundary_id,
                generic_formal_ordinal: method_param_index as u32,
                static_machine_ordinal: ordinal,
                binder_id,
                native_ordinal: native_callback.native_ordinal,
                inbound_boundary,
                inbound_trait_symbol,
                inbound_owner_name: std::sync::Arc::from(inbound_owner_name),
                inbound_method_name: std::sync::Arc::from(inbound_method_name),
                body_machine,
                body_span,
            });
        }
    }

    for row in &mut context.lowered_requirements {
        if let Some(method) = context
            .specialized_boundary_methods
            .iter()
            .find(|method| method.boundary_id == row.boundary)
        {
            row.constants.clear();
            row.constants.extend_from_slice(&method.const_overrides);
            for (slot, &argument) in method.type_args.iter().enumerate() {
                if !row.constants.iter().any(|&(index, _)| index == slot)
                    && let Some(ty) = typed_trees::side_table::TypeId::new(argument)
                    && let Some(value) = context.typed.type_pool.const_u64_value(ty)
                {
                    row.constants.push((slot, value));
                }
            }
        }
        for callback in &native_callbacks {
            if callback.registrar_boundary == row.boundary
                && let Some(span) = callback.body_span
            {
                row.callbacks
                    .push((callback.generic_formal_ordinal as usize, span));
            }
        }
    }

    let mut conformance_member_machines = arena::IdSet::new();
    for member in &conformance_members {
        conformance_member_machines.insert(member.machine_id);
    }
    let mut roots = SideTableLoweredRoots {
        service_aliases: context.service_aliases.clone(),
        private_helpers: context
            .machine_plans
            .iter()
            .filter_map(|plan| {
                let context::MachineSource::Item(_) = plan.source else {
                    return None;
                };
                let declaration = context.machine_decl(plan.source)?;
                (!declaration.is_public
                    && !declaration.boundary
                    && !declaration.bodyless
                    && !conformance_member_machines.contains(plan.machine_id))
                .then_some(plan.machine_id)
            })
            .collect(),
        service_owners: context
            .service_keys
            .iter()
            .map(|key| match key {
                context::ServiceKey::Declaration(owner)
                | context::ServiceKey::Applied(owner, _) => Some(*owner),
                context::ServiceKey::Unresolved(_) | context::ServiceKey::Intrinsic(_) => None,
            })
            .collect(),
        indexed_helpers: indexed_helpers(&context),
        erased_private_machines: std::mem::take(&mut context.erased_private_machines),
        specializations: Vec::new(),
        machines: extra_root_machines,
        policy_machines,
        machine_sources,
        boundary_sources,
        specialized_boundary_operands,
        native_callbacks,
        specialized_boundary_methods: context.specialized_boundary_methods.clone(),
    };
    let frozen_tail_commit = pending_tail_plan.take().and_then(|pending| {
        let (pre_id, added_id) = captured_tail_identities.take()?;
        let snapshot = matched_prelude_declarations?;
        if captured_tail_names.len()
            != (pending.last_machine_id.get() - pending.first_machine_id.get() + 1) as usize
        {
            return None;
        }
        Some((
            snapshot,
            pending,
            captured_tail_names,
            captured_tail_calls,
            pre_id,
            added_id,
        ))
    });
    attach_prepared_providers(
        entry,
        &mut elaboration,
        PreparedProviderInputs {
            selections: prepared_provider_selections,
            conformance_members: &conformance_members,
            lowered_requirements: &context.lowered_requirements,
            native_services: target.native_services,
            roots: &roots,
            sources,
        },
        prelude_reuse.finished_storage,
        frozen_tail_hit
            .as_ref()
            .map(|tail| tail.elaboration.as_ref()),
        frozen_tail_commit,
    )?;
    wasm_providers::attach(
        &mut elaboration,
        prepared_provider_selections,
        &wasm_members,
    )
    .map_err(|reason| refuse(entry, Construct::Machine, Unserved::Declaration(reason)))?;
    queue_native_callback_conformances(
        entry,
        &mut elaboration,
        &context,
        &roots.native_callbacks,
        &conformance_members,
        sources,
    )?;
    // The callback template commits to the final contract, including the write frame inferred during storage planning.
    attach_static_callback_conformance_questions(&callback_plans, &context, &mut elaboration);
    let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
    attach_side_table_closed_reach_applications(
        callback_plans,
        &context,
        &mut elaboration.module,
        &mut identities,
    )?;
    attach_boundary_slot_specialization_identities(
        &context,
        &mut elaboration.module,
        &mut identities,
    );
    elaboration.module.identities = identities.build();
    elaboration.private_helpers = roots
        .private_helpers
        .iter()
        .copied()
        .filter(|machine| *machine != entry || input.entry_specialization.is_none())
        .collect();
    roots.specializations = context.spec_to_machine;
    if publication == terminal_codec::TerminalPublication::Invocation
        && let Some(files) = sources
    {
        populate_side_table_proof_scope(
            &mut elaboration,
            semantic_vocabulary::compiler_evaluation::DeclarationCustody::UnownedUser,
            Some((&roots, files)),
        );
    }
    Ok((
        elaboration,
        collected_calls,
        roots,
        context.lowered_requirements,
    ))
}

pub(in crate::side_table_lowering) fn queue_native_callback_conformances(
    entry: MachineId,
    elaboration: &mut Elaboration,
    context: &context::SideTableContext<'_>,
    callbacks: &[context::LoweredNativeCallback],
    conformance_members: &[SideTableLoweredConformanceMember],
    sources: Option<&source_symbol_table::source_inputs::SourceMap>,
) -> Checked<()> {
    if callbacks.is_empty() {
        return Ok(());
    }
    let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
    for callback in callbacks {
        let boundary_id = callback.inbound_boundary;
        let Some(boundary) = elaboration.module.boundary_machine(boundary_id) else {
            continue;
        };
        let member_info = conformance_members
            .iter()
            .find(|member| member.machine_id == callback.body_machine);
        let (conformance_symbol_id, provider_name, package): (
            u32,
            String,
            Option<semantic_vocabulary::PackageKeyIdentity>,
        ) = if let Some(member) = member_info {
            let conformance_name = context
                .item_for_symbol(member.conformance_symbol_id)
                .and_then(|handle| match context.syntax.items.item(handle) {
                    syntax_trees::item::Item::Conformance(conformance) => conformance
                        .alias
                        .as_ref()
                        .map(|alias| alias.as_str(context.syntax).to_owned()),
                    _ => None,
                })
                .unwrap_or_else(|| format!("{}Provider", callback.inbound_owner_name));
            let package = context
                .item_for_symbol(member.conformance_symbol_id)
                .and_then(|handle| match context.syntax.items.item(handle) {
                    syntax_trees::item::Item::Conformance(conformance) => {
                        let source_id = conformance
                            .alias
                            .as_ref()
                            .unwrap_or(&conformance.trait_name)
                            .source_span()
                            .source_id;
                        sources
                            .and_then(|map| map.get(source_id))
                            .and_then(|file| file.package_identity)
                    }
                    _ => None,
                });
            (member.conformance_symbol_id, conformance_name, package)
        } else {
            (
                callback.body_machine.get() as u32,
                format!("{}Provider", callback.inbound_owner_name),
                None,
            )
        };
        let provider_declaration = identities.intern(&provider_name);
        let already_queued = elaboration.static_conformances.iter().any(|question| {
            question.implementation
                == terminal_check_tables::contracts::StaticImplementation::Machine(
                    callback.body_machine,
                )
                && question
                    .provider
                    .as_ref()
                    .is_some_and(|provider| provider.boundary == boundary_id)
        });
        if already_queued {
            continue;
        }
        let scalar_parameters: Vec<terminal_psi::ValueDeclaration> = boundary
            .scalar_parameters
            .iter()
            .enumerate()
            .map(|(index, &scalar_type)| terminal_psi::ValueDeclaration {
                id: semantic_vocabulary::ValueId::new((index as u64) + 1)
                    .expect("nonzero value id"),
                scalar_type,
                qualifications: semantic_vocabulary::ScalarQualificationSetId::ZERO,
            })
            .collect();
        let result = match &boundary.result {
            terminal_psi::BoundaryMachineResult::Unit => terminal_psi::TerminalMachineResult::Unit,
            terminal_psi::BoundaryMachineResult::Scalar(qualified_scalar) => {
                terminal_psi::TerminalMachineResult::Scalar(terminal_psi::ValueDeclaration {
                    id: semantic_vocabulary::ValueId::new((scalar_parameters.len() as u64) + 1)
                        .expect("nonzero result value id"),
                    scalar_type: qualified_scalar.scalar_type,
                    qualifications: qualified_scalar.qualifications,
                })
            }
            terminal_psi::BoundaryMachineResult::Structural(structural) => {
                terminal_psi::TerminalMachineResult::Structural(
                    terminal_psi::StructuralResultDeclaration {
                        place: semantic_vocabulary::PlaceId::new(
                            (boundary.structural_parameters.len() as u64) + 1,
                        )
                        .expect("nonzero result place id"),
                        structural_type: structural.structural_type,
                        multiplicity: structural.multiplicity,
                        qualifications: structural.qualifications.clone(),
                        projected_qualifications: structural.projected_qualifications.clone(),
                        reference_sources: Vec::new(),
                    },
                )
            }
        };
        let mut ensures: Vec<terminal_psi::ContractClause> = boundary
            .scalar_ensures
            .iter()
            .enumerate()
            .map(|(index, proposition)| terminal_psi::ContractClause {
                obligation: semantic_vocabulary::ObligationId::new((index as u64) + 1)
                    .expect("nonzero obligation id"),
                proposition: proposition.clone(),
            })
            .collect();
        for guarantee in &boundary.content_guarantees {
            if let terminal_psi::BoundaryContentGuarantee::Conservation(conservation) = guarantee {
                let next_id = (ensures.len() as u64) + 1;
                ensures.push(terminal_psi::ContractClause {
                    obligation: semantic_vocabulary::ObligationId::new(next_id)
                        .expect("nonzero obligation id"),
                    proposition: semantic_vocabulary::Proposition::ContentConservation(
                        conservation.conservation.clone(),
                    ),
                });
            }
        }
        let proof = terminal_psi::MachineContract {
            id: semantic_vocabulary::ContractId::new(1).expect("nonzero contract id"),
            declaration: None,
            selected_application: None,
            parameters: scalar_parameters.clone(),
            parameter_order: boundary.parameter_order.clone(),
            structural_parameters: boundary.structural_parameters.clone(),
            result: result.clone(),
            result_lifetimes: None,
            entry_claims: Vec::new(),
            declared_service_reach: None,
            declared_synchronous_entries: None,
            declared_crash_routes: None,
            declared_suspension: None,
            declared_blocking: None,
            declared_must_suspend: false,
            declared_must_block: false,
            declared_must_crash: false,
            published_may_suspend: boundary
                .declaration
                .as_ref()
                .is_some_and(|decl| decl.source.published_may_suspend),
            published_may_block: boundary
                .declaration
                .as_ref()
                .is_some_and(|decl| decl.source.published_may_block),
            closed_reach_application: None,
            published_service_ceiling: boundary.published_service_ceiling.clone(),
            published_synchronous_entries: boundary.published_synchronous_entries.clone(),
            published_writes: None,
            termination: if boundary.unconditional_termination {
                semantic_vocabulary::Termination::Terminates
            } else {
                semantic_vocabulary::Termination::NoGuarantee
            },
            content_entry_claims: Vec::new(),
            crash_routes: boundary.crash_routes.clone(),
            erased_scalar_formals: Vec::new(),
            erased_proof_formals: Vec::new(),
            membership_requires: boundary.membership_requires.clone(),
            membership_ensures: boundary.membership_ensures.clone(),
            termination_premises: Vec::new(),
            requires: boundary.scalar_requires.clone(),
            source_checked_requires: Vec::new(),
            ensures,
            outcome_specific_ensures: Vec::new(),
        };
        let required = terminal_check_tables::contracts::CallableHeader {
            scalar_parameters,
            parameter_order: boundary.parameter_order.clone(),
            structural_parameters: boundary.structural_parameters.clone(),
            result,
            proof,
            crash_policy: semantic_vocabulary::CallableCrashPolicy::Closed,
        };
        let invocations = elaboration
            .module
            .execution
            .callables
            .boundary_envelope(boundary_id)
            .map(|envelope| envelope.invocations.clone())
            .unwrap_or_else(|| {
                boundary
                    .published_synchronous_entries
                    .iter()
                    .copied()
                    .map(terminal_psi::TerminalCallableInvocation::Service)
                    .collect()
            });
        let envelope = terminal_check_tables::contracts::StaticCallableEnvelope {
            service_reach: terminal_check_tables::contracts::StaticServiceCeiling::Closed(
                boundary.published_service_ceiling.clone(),
            ),
            invocations,
            suspends: boundary
                .declaration
                .as_ref()
                .is_some_and(|decl| decl.source.published_may_suspend),
            blocks: boundary
                .declaration
                .as_ref()
                .is_some_and(|decl| decl.source.published_may_block),
            termination: if boundary.unconditional_termination {
                terminal_psi::TerminalCallableTermination::Terminates {
                    premises: Vec::new(),
                }
            } else {
                terminal_psi::TerminalCallableTermination::NotGuaranteed
            },
        };
        let declaration_handle = symbols::SymbolHandle::from_parts(conformance_symbol_id.max(1), 1);
        let requirement_handle =
            symbols::SymbolHandle::from_parts(callback.inbound_trait_symbol.max(1), 1);
        let source_requirement = format!(
            "{}::{}",
            callback.inbound_owner_name, callback.inbound_method_name
        );
        let source_candidate = format!("{provider_name}::{}", callback.inbound_method_name);
        elaboration.static_conformances.push(
            terminal_check_tables::contracts::StaticConformanceQuestion {
                declaration: declaration_handle,
                requirement: requirement_handle,
                application: Box::from(callback.inbound_owner_name.as_ref()),
                implementation: terminal_check_tables::contracts::StaticImplementation::Machine(
                    callback.body_machine,
                ),
                captured_scalars: Vec::new(),
                required,
                envelope,
                provider: Some(terminal_check_tables::contracts::StaticProviderCandidate {
                    boundary: boundary_id,
                    declaration: terminal_psi::NominalDeclarationIdentity::new(
                        provider_declaration,
                    ),
                    provider_identity: provider_name.into_boxed_str(),
                    source_requirement: source_requirement.into_boxed_str(),
                    source_candidate: source_candidate.into_boxed_str(),
                    package,
                }),
            },
        );
    }
    elaboration.module.identities = identities.build();
    let _ = entry;
    Ok(())
}
