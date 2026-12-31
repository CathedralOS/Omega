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
    pub(super) has_prelude_snapshot: bool,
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

pub(super) fn prepare_provider_roots(
    config: ProviderRootsConfig<'_>,
    mut context: SideTableContext<'_>,
    mut elaboration: Elaboration,
    mathematics: MathematicalSignature,
    callback_plans: std::collections::VecDeque<CallbackPlan>,
    wasm_members: Vec<wasm_providers::Member>,
    collected_calls: Vec<SideTableCallSite>,
    scratch_stats: SideTableScratchStats,
    tail_capture: TailCapture,
) -> Checked<LoweredSideTableBodies> {
    let ProviderRootsConfig {
        input,
        sources,
        target,
        extra_root_symbols,
        calling_policy_specs,
        prepared_provider_selections,
        publication,
        entry,
        has_prelude_snapshot,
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
                return Err(Unserved::Machine("policy declaration source order").at_machine(entry));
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
    let mut inbound_boundary_members: Option<
        arena::FlatFnvMap<
            u32,
            (
                u32,
                syntax_trees::item::ItemHandle,
                syntax_trees::item::StateSignatureHandle,
            ),
        >,
    > = None;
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
            let boundary_member_index = inbound_boundary_members.get_or_insert_with(|| {
                let mut map = arena::FlatFnvMap::new();
                for &item_handle in context.syntax.root_item_handles() {
                    let syntax_trees::item::Item::Trait(trait_def) =
                        context.syntax.items.item(item_handle)
                    else {
                        continue;
                    };
                    let Some(owner_sym) = context
                        .resolved
                        .item_symbol(context.dense_index, item_handle)
                    else {
                        continue;
                    };
                    for &signature_handle in
                        context.syntax.items.state_signatures(trait_def.machines)
                    {
                        if let Some(member_symbol) =
                            context.resolved.boundary_member(signature_handle)
                            && !map.contains_key(member_symbol.raw())
                        {
                            map.insert(
                                member_symbol.raw(),
                                (owner_sym.raw(), item_handle, signature_handle),
                            );
                        }
                    }
                }
                map
            });
            let Some(&(inbound_trait_symbol, trait_item_handle, signature_handle)) =
                boundary_member_index.get(inbound_member_symbol.raw())
            else {
                continue;
            };
            let syntax_trees::item::Item::Trait(inbound_trait_def) =
                context.syntax.items.item(trait_item_handle)
            else {
                continue;
            };
            let inbound_owner_name = inbound_trait_def.name.as_str(context.syntax).to_owned();
            let inbound_method_name = context
                .syntax
                .items
                .state_signature(signature_handle)
                .name
                .as_str(context.syntax)
                .to_owned();
            let argument_slot = trait_param_count + method_param_index;
            let Some(&raw_arg) = method.type_args.get(argument_slot) else {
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

    let mut boundary_method_index: Vec<(semantic_vocabulary::BoundaryMachineId, usize)> = context
        .specialized_boundary_methods
        .iter()
        .enumerate()
        .map(|(method_slot, method)| (method.boundary_id, method_slot))
        .collect();
    boundary_method_index.sort_unstable();
    let mut native_callback_index: Vec<(semantic_vocabulary::BoundaryMachineId, usize)> =
        native_callbacks
            .iter()
            .enumerate()
            .map(|(callback_slot, callback)| (callback.registrar_boundary, callback_slot))
            .collect();
    native_callback_index.sort_unstable();
    for row in &mut context.lowered_requirements {
        let method_pos =
            boundary_method_index.partition_point(|&(boundary_id, _)| boundary_id < row.boundary);
        if let Some(&(_, method_slot)) = boundary_method_index
            .get(method_pos)
            .filter(|&&(boundary_id, _)| boundary_id == row.boundary)
        {
            let method = &context.specialized_boundary_methods[method_slot];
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
        let mut callback_pos = native_callback_index
            .partition_point(|&(registrar_boundary, _)| registrar_boundary < row.boundary);
        while let Some(&(registrar_boundary, callback_slot)) =
            native_callback_index.get(callback_pos)
        {
            if registrar_boundary != row.boundary {
                break;
            }
            let callback = &native_callbacks[callback_slot];
            if let Some(span) = callback.body_span {
                row.callbacks
                    .push((callback.generic_formal_ordinal as usize, span));
            }
            callback_pos += 1;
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
        if !has_prelude_snapshot {
            return None;
        }
        let (pre_id, added_id) = captured_tail_identities.take()?;
        if captured_tail_names.len()
            != (pending.last_machine_id.get() - pending.first_machine_id.get() + 1) as usize
        {
            return None;
        }
        Some((
            pending,
            captured_tail_names,
            captured_tail_calls,
            pre_id,
            added_id,
        ))
    });
    let (policy_selections, native_boundaries) = prepare_provider_contracts(
        entry,
        &mut elaboration,
        PreparedProviderInputs {
            selections: prepared_provider_selections,
            conformance_members: &conformance_members,
            lowered_requirements: &context.lowered_requirements,
            native_services: target.native_services,
            roots: &roots,
        },
    )?;
    let post_storage = extract_post_storage(
        &mut context,
        callback_plans,
        wasm_members,
        &roots.native_callbacks,
        &conformance_members,
        sources,
        policy_selections,
        native_boundaries,
    );
    roots.specializations = context.spec_to_machine;
    let lowered_requirements = context.lowered_requirements;
    // `context` drops here at the end of Stage 05a; `LoweredSideTableBodies`
    // retains zero borrows of frozen syntax or Stages 02–04 side-tables.
    Ok(LoweredSideTableBodies {
        entry,
        has_entry_specialization: input.entry_specialization.is_some(),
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

pub(in crate::side_table_lowering) fn finish_provider_roots(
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
        prepared_provider_selections,
        prelude_reuse,
    } = request;

    let capture_tail =
        frozen_tail_commit
            .as_ref()
            .map(|(pending, _, _, pre_identities, added_identities)| {
                crate::elaboration::TailStorageCapture {
                    first_machine_id: pending.first_machine_id,
                    last_machine_id: pending.last_machine_id,
                    pre_identities,
                    added_identities,
                }
            });
    let captured_elab = crate::elaboration::finish_side_table_storage(
        entry,
        &mut elaboration,
        crate::elaboration::FinishSideTableStorageOptions {
            sources,
            prelude_ledger: prelude_reuse.finished_storage,
            frozen_tail: frozen_tail_hit
                .as_ref()
                .map(|tail| tail.elaboration.as_ref()),
            capture_tail,
        },
    )?;
    if let (Some(snapshot), Some((pending, tail_names, tail_calls, _, _)), Some(frozen_elab)) = (
        prelude_reuse.declarations,
        frozen_tail_commit,
        captured_elab,
    ) {
        snapshot.record_tail_plan(
            pending,
            tail_names,
            tail_calls,
            std::sync::Arc::new(frozen_elab),
        );
    }
    if !extra_roots.policy_machines.is_empty() {
        populate_side_table_proof_scope(
            &mut elaboration,
            semantic_vocabulary::compiler_evaluation::DeclarationCustody::Missing,
            sources.map(|files| (&extra_roots, files)),
        );
    }
    apply_post_storage(
        entry,
        &mut elaboration,
        prepared_provider_selections,
        post_storage,
    )?;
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
    })
}
