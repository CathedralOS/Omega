// Checked machine declarations, operational envelopes, acyclic private
// termination fixed-point, transitive service reach, and callback plans.

use super::*;

pub(super) fn publish_envelopes_and_reach(
    context: &mut SideTableContext<'_>,
    bodies: &arena::IdTable<MachineId, crate::body::Body>,
    signatures: &arena::IdTable<MachineId, crate::body::Signature>,
    activation_steps: &[(semantic_vocabulary::BoundaryMachineId, MachineId)],
    elaboration: &mut Elaboration,
) -> Checked<(
    arena::IdTable<MachineId, Option<terminal_psi::TerminalMachineEnvelope>>,
    std::collections::VecDeque<CallbackPlan>,
)> {
    // Populate per-machine checked declarations and operational envelopes so Stage 06
    // (`effects/ceilings.rs` and `psi/semantics/invocations/callable_envelopes.rs`)
    // verifies every lowered machine's operational contract.
    // Derive termination for private machines whose CFG is acyclic and whose
    // direct callees all terminate (least fixed point, matching legacy `envelopes.rs`).
    let mut planned_conformance_items: arena::FlatFnvMap<(u32, u32), ()> = arena::FlatFnvMap::new();
    for candidate in &context.machine_plans {
        if let Some(conf_item) = candidate.source.conformance() {
            planned_conformance_items.insert((conf_item.arena_index(), conf_item.generation()), ());
        }
    }
    let mut derived_terminates = arena::IdSet::new();
    for machine in &elaboration.module.machines {
        if machine.contract.termination == semantic_vocabulary::Termination::Terminates {
            derived_terminates.insert(machine.id);
        }
    }
    // Private machines that explicitly opted out of termination (`terminates?` ->
    // `terminates_guarantee == false`, such as `omits_term` or `silent_acyclic`) must NOT
    // be silently promoted to `Terminates`. Only private machines with no authored
    // `terminates?` opt-out (e.g. `terminates_guarantee == true` or nested states)
    // already start in `derived_terminates`; private machines with `terminates?` stay silent.
    let private_eligible: Vec<MachineId> = elaboration
        .module
        .machines
        .iter()
        .filter(|machine| {
            !derived_terminates.contains(machine.id)
                && context
                    .machine_plan(machine.id)
                    .and_then(|plan| context.machine_decl(plan.source))
                    .is_some_and(|decl| {
                        !decl.is_public
                            && !decl.bodyless
                            && !decl.boundary
                            && decl.terminates_guarantee
                    })
                && machine_cfg_is_acyclic(machine)
                && machine_has_only_direct_calls(machine)
        })
        .map(|machine| machine.id)
        .collect();
    loop {
        let mut changed = false;
        for &candidate_id in &private_eligible {
            if derived_terminates.contains(candidate_id) {
                continue;
            }
            let Some(machine) = elaboration.module.machine(candidate_id) else {
                continue;
            };
            let all_callees_terminate = machine_direct_callees(machine).all(|callee_id| {
                callee_id != candidate_id && derived_terminates.contains(callee_id)
            });
            if all_callees_terminate {
                derived_terminates.insert(candidate_id);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let mut machine_envelopes = arena::IdTable::<MachineId, _>::default();
    let mut derived_invokes_machines = arena::IdSet::new();
    let mut inferred_callable_parameters = arena::IdSet::new();
    for (machine_id, signature) in signatures.iter() {
        let machine_slot = elaboration.module.machine_position(machine_id);
        let machine_row = machine_slot.map(|slot| &elaboration.module.machines[slot]);
        let suspends = machine_row.map_or_else(
            || signature.operational.suspension.unwrap_or(false),
            |machine| machine.published_may_suspend,
        );
        let blocks = machine_row.map_or_else(
            || signature.operational.blocking.unwrap_or(false),
            |machine| machine.published_may_block,
        );
        let termination = if derived_terminates.contains(machine_id) {
            let contract = &machine_row
                .ok_or_else(|| {
                    refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Machine("missing termination contract"),
                    )
                })?
                .contract;
            terminal_psi::TerminalCallableTermination::Terminates {
                premises: terminal_semantics::callable_envelopes::contract_progress_premises(
                    &contract.parameter_order,
                    &contract.structural_parameters,
                    &contract.termination_premises,
                )
                .map_err(|detail| {
                    refuse(machine_id, Construct::Machine, Unserved::Contract(detail))
                })?,
            }
        } else {
            terminal_psi::TerminalCallableTermination::NotGuaranteed
        };
        let mut invocations = Vec::new();
        if let Some(plan) = context.machine_plan(machine_id)
            && let Some(machine_decl) = context.machine_decl(plan.source)
        {
            if !machine_decl.service_reach_keyword_source_spans.is_empty() {
                let open_conformance = context
                    .syntax
                    .items
                    .type_parameters(machine_decl.type_parameters)
                    .iter()
                    .enumerate()
                    .any(|(ordinal, param)| {
                        let syntax_trees::item::TypeParameterKind::Const { type_reference } =
                            param.kind
                        else {
                            return false;
                        };
                        if !type_reference.is_valid() {
                            return false;
                        }
                        let Some(owner) = context
                            .resolved
                            .type_symbol(context.dense_index, type_reference)
                        else {
                            return false;
                        };
                        let Some(trait_handle) = context.item_for_symbol(owner.raw()) else {
                            return false;
                        };
                        let syntax_trees::item::Item::Trait(trait_def) =
                            context.syntax.items.item(trait_handle)
                        else {
                            return false;
                        };
                        if trait_def.machines.is_empty()
                            && trait_def.parents.is_empty()
                            && trait_def.refines.is_none()
                        {
                            return false;
                        }
                        // A finite ceiling may only consume closed evidence.
                        // Require a unique, monomorphic named implementation of
                        // this very trait and a planned concrete method. Its
                        // ordinary calls retain the declared ceiling at Stage 06.
                        let Some(&argument) = context.plan_type_args(plan).get(ordinal) else {
                            return true;
                        };
                        if context.static_machine_source(argument).is_some() {
                            return false;
                        }
                        let Some(item) = context.service_implementation(argument, type_reference)
                        else {
                            return true;
                        };
                        let syntax_trees::item::Item::Conformance(record) =
                            context.syntax.root_item(item)
                        else {
                            return true;
                        };
                        let conf_symbol = context
                            .resolved
                            .item_symbol(context.dense_index, item)
                            .map(symbol_resolved_trees::side_table::SymbolId::raw);
                        let has_planned_member = planned_conformance_items
                            .contains_key((item.arena_index(), item.generation()))
                            || conf_symbol.is_some_and(|conf_sym| {
                                context
                                    .syntax
                                    .items
                                    .conformance_members(record.members)
                                    .iter()
                                    .enumerate()
                                    .any(|(ord, member)| {
                                        matches!(
                                            member,
                                            syntax_trees::item::ConformanceMember::Selection { .. }
                                        ) && context
                                            .resolved
                                            .conformance_member_symbol(conf_sym, ord)
                                            .and_then(|ms| context.resolved.selected_machine(ms))
                                            .is_some()
                                    })
                            });
                        !record.type_parameters.is_empty()
                            || !context.conformance_satisfies_trait(item, owner)
                            || !has_planned_member
                    });
                if open_conformance {
                    return Err(refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Contract(
                            "open conformance evidence service reach under finite generic ceiling",
                        ),
                    ));
                }
            }
            // A checked body forwards synchronous entry demands even across a public API.
            // A bodyless requirement with no clause promises no re-entry.
            let infer_entries = machine_decl.invokes.is_empty() && !machine_decl.bodyless;
            let infer_parameters = infer_entries
                && !machine_decl.boundary
                && matches!(plan.source, self::context::MachineSource::Item(_));
            if infer_entries {
                derived_invokes_machines.insert(machine_id);
            }
            if infer_parameters {
                inferred_callable_parameters.insert(machine_id);
            }
            if !machine_decl.invokes.is_empty() {
                let entries = context
                    .machine_state(plan.source, plan.state_index)
                    .map(|state| state.parameters)
                    .and_then(|parameters| {
                        context.authored_invocations(machine_decl.invokes, parameters)
                    })
                    .ok_or_else(|| {
                        refuse(
                            machine_id,
                            Construct::Machine,
                            Unserved::Contract(
                                "synchronous service invocation entry in invokes clause",
                            ),
                        )
                    })?;
                invocations.extend(
                    context.parameter_invocations(&signature.parameters, entries.parameters),
                );
                invocations.extend(
                    entries
                        .services
                        .into_iter()
                        .map(terminal_psi::TerminalCallableInvocation::Service),
                );
            } else if infer_parameters
                && signature
                    .parameters
                    .iter()
                    .any(|ty| matches!(ty, crate::ValueType::Record(..)))
                && let Some(body) = bodies.get(machine_id)
                && body.has_selected_call
            {
                crate::read::services::projected_invocations(
                    machine_id,
                    signature,
                    body,
                    &context.records,
                    &context.callables,
                    &mut invocations,
                )?;
            }
        }
        let mut service_reach = machine_slot
            .map(|slot| &mut elaboration.module.machines[slot])
            .map(|machine| {
                for invocation in &invocations {
                    if let terminal_psi::TerminalCallableInvocation::Service(service_id) =
                        invocation
                    {
                        // Synchronous re-entry grants no authority to use the service.
                        machine.published_synchronous_entries.push(*service_id);
                    }
                }
                if let Some(ref declared) = machine.declared_service_reach {
                    machine.published_service_ceiling = declared.clone();
                } else {
                    let mut inferred_services = Vec::new();
                    for block in &machine.blocks {
                        for operation in &block.operations {
                            match operation.kind {
                                terminal_psi::OperationKind::PortWrite { service, .. }
                                | terminal_psi::OperationKind::GlobalDescriptorTable {
                                    service,
                                    ..
                                } => inferred_services.push(service),
                                terminal_psi::OperationKind::RegisterAccess {
                                    service: Some(service),
                                    ..
                                } => inferred_services.push(service),
                                _ => {}
                            }
                        }
                        if let terminal_psi::Terminator::PrivilegeExit {
                            machine_control,
                            interrupt_control,
                            ..
                        } = &block.terminator
                        {
                            inferred_services.push(*machine_control);
                            inferred_services.push(*interrupt_control);
                        }
                    }
                    machine.published_service_ceiling.extend(inferred_services);
                }
                machine.published_synchronous_entries.sort_unstable();
                machine.published_synchronous_entries.dedup();
                machine.published_service_ceiling.sort_unstable();
                machine.published_service_ceiling.dedup();
                if let Some(declared_reach) = machine.declared_service_reach.as_mut() {
                    declared_reach.sort_unstable();
                    declared_reach.dedup();
                }
                machine.published_service_ceiling.clone()
            })
            .unwrap_or_default();
        service_reach.sort_unstable();
        service_reach.dedup();
        invocations.sort_unstable();
        invocations.dedup();
        let stored = machine_envelopes.push(Some(terminal_psi::TerminalMachineEnvelope {
            machine: machine_id,
            envelope: terminal_psi::TerminalCallableEnvelope {
                service_reach,
                invocations,
                suspends,
                blocks,
                termination,
            },
        }));
        if stored != machine_id {
            return Err(refuse(
                machine_id,
                Construct::Machine,
                Unserved::Machine("machine envelope order"),
            ));
        }
    }
    // Checked bodies infer transitive service reach even when exported.
    // Keep explicit invocation contracts independent of inferred reach.
    let mut inferred_service_machines = arena::IdSet::new();
    for plan in &context.machine_plans {
        if matches!(plan.source, self::context::MachineSource::Item(_))
            && let Some(decl) = context.machine_decl(plan.source)
            && !decl.bodyless
            && !decl.boundary
            && decl.service_reaches.is_empty()
            && decl.service_reach_keyword_source_spans.is_empty()
        {
            inferred_service_machines.insert(plan.machine_id);
        }
    }
    if !inferred_service_machines.is_empty() {
        // Resolve each edge once. The catalog stays fixed during propagation.
        let mut call_edges = Vec::new();
        for (caller, machine) in elaboration.module.machines.iter().enumerate() {
            if !inferred_service_machines.contains(machine.id) {
                continue;
            }
            let mut add_edge = |callee| {
                if let Some(target) = elaboration.module.machine_position(callee)
                    && target != caller
                {
                    call_edges.push((caller, target));
                }
            };
            for block in &machine.blocks {
                for operation in &block.operations {
                    if let Some(callee) = operation.kind.direct_callee() {
                        add_edge(callee);
                    }
                }
                if let terminal_psi::Terminator::InvokeNoNormal { callee, .. } = &block.terminator {
                    add_edge(*callee);
                }
            }
        }
        loop {
            let mut changed = false;
            for &(source, target) in &call_edges {
                let [caller, callee] = elaboration
                    .module
                    .machines
                    .get_disjoint_mut([source, target])
                    .expect("distinct catalog slots for non-self calls");
                let callee_reach = &callee.published_service_ceiling;
                let callee_sync = &callee.published_synchronous_entries;
                if callee_reach.is_empty() && callee_sync.is_empty() {
                    continue;
                }
                let prev_reach = caller.published_service_ceiling.len();
                let prev_sync = caller.published_synchronous_entries.len();
                for service_id in callee_reach {
                    if !caller.published_service_ceiling.contains(service_id) {
                        caller.published_service_ceiling.push(*service_id);
                    }
                }
                if caller.declared_synchronous_entries.is_none() {
                    for service_id in callee_sync {
                        if !caller.published_synchronous_entries.contains(service_id) {
                            caller.published_synchronous_entries.push(*service_id);
                        }
                    }
                }
                if caller.published_service_ceiling.len() != prev_reach
                    || caller.published_synchronous_entries.len() != prev_sync
                {
                    caller.published_service_ceiling.sort_unstable();
                    caller.published_synchronous_entries.sort_unstable();
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        for (_, env_slot) in machine_envelopes.iter_mut() {
            let Some(env) = env_slot.as_mut() else {
                continue;
            };
            if !inferred_service_machines.contains(env.machine) {
                continue;
            }
            if let Some(machine) = elaboration.module.machine(env.machine) {
                env.envelope.service_reach = machine.published_service_ceiling.clone();
                for &service_id in &machine.published_synchronous_entries {
                    let entry = terminal_psi::TerminalCallableInvocation::Service(service_id);
                    if !env.envelope.invocations.contains(&entry) {
                        env.envelope.invocations.push(entry);
                    }
                }
                env.envelope.invocations.sort_unstable();
                env.envelope.invocations.dedup();
            }
        }
    }

    // Propagate authored `reaches` ceilings on boundary requirements (e.g.
    // `boundary trait Mark { machine read() -> u64 reaches Mark; }`) onto their
    // published `BoundaryMachineDeclaration` so Stage 06 enforces caller ceilings.
    let mut updated_boundary_reach = false;
    for (boundary_id, boundary_source) in context.boundaries.rows.iter() {
        // A sealed step executes exactly its specialization's worker. Publish
        // those effects on the step, never on the non-executing preparation.
        let worker = activation_steps
            .iter()
            .find(|(step, _)| *step == boundary_id)
            .map(|(_, worker)| {
                elaboration
                    .module
                    .machine_position(*worker)
                    .expect("activation publication resolved the selected body")
            })
            .map(|index| &elaboration.module.machines[index]);
        let reaches = match (&boundary_source.signature.reaches, worker) {
            (_, Some(body)) => body.published_service_ceiling.as_slice(),
            (crate::body::Ceiling::Authored(services), None) => services.as_slice(),
            (crate::body::Ceiling::Inferred, None) => &[],
        };
        if !reaches.is_empty()
            && let Some(published) = elaboration
                .module
                .interfaces
                .boundary_machines
                .iter_mut()
                .find(|entry| entry.id == boundary_id)
        {
            for &service_id in reaches {
                if !published.service_reach_is_installation_bound
                    && !published.fixed_service_reach.contains(&service_id)
                {
                    published.fixed_service_reach.push(service_id);
                    updated_boundary_reach = true;
                }
                if !published.published_service_ceiling.contains(&service_id) {
                    published.published_service_ceiling.push(service_id);
                    updated_boundary_reach = true;
                }
            }
            published.fixed_service_reach.sort_unstable();
            published.published_service_ceiling.sort_unstable();
            if let Some(boundary_env) = elaboration
                .module
                .execution
                .callables
                .boundary_envelopes
                .iter_mut()
                .flatten()
                .find(|entry| entry.boundary == boundary_id)
            {
                boundary_env.envelope.service_reach = published.published_service_ceiling.clone();
            }
        }
        let invokes = match (&boundary_source.signature.invokes, worker) {
            (_, Some(body)) => body.published_synchronous_entries.as_slice(),
            (crate::body::Ceiling::Authored(entries), None) => entries.as_slice(),
            (crate::body::Ceiling::Inferred, None) => &[],
        };
        if !invokes.is_empty()
            && let Some(published) = elaboration
                .module
                .interfaces
                .boundary_machines
                .iter_mut()
                .find(|entry| entry.id == boundary_id)
        {
            for &service_id in invokes {
                if !published
                    .published_synchronous_entries
                    .contains(&service_id)
                {
                    published.published_synchronous_entries.push(service_id);
                }
            }
            published.published_synchronous_entries.sort_unstable();
            if let Some(boundary_env) = elaboration
                .module
                .execution
                .callables
                .boundary_envelopes
                .iter_mut()
                .flatten()
                .find(|entry| entry.boundary == boundary_id)
            {
                for &service_id in &published.published_synchronous_entries {
                    let invocation = terminal_psi::TerminalCallableInvocation::Service(service_id);
                    if !boundary_env.envelope.invocations.contains(&invocation) {
                        boundary_env.envelope.invocations.push(invocation);
                    }
                }
                boundary_env.envelope.invocations.sort_unstable();
                boundary_env.envelope.invocations.dedup();
            }
        }
    }
    let callback_plans = prepare_callback_plans(context, &mut elaboration.module);
    if updated_boundary_reach || !derived_invokes_machines.is_empty() {
        propagate_boundary_services(
            &mut elaboration.module,
            updated_boundary_reach,
            &derived_invokes_machines,
        );
    }
    if updated_boundary_reach {
        for machine in &elaboration.module.machines {
            if machine.declared_service_reach.is_none()
                && let Some(Some(entry)) = machine_envelopes.get_mut(machine.id)
            {
                entry.envelope.service_reach = machine.published_service_ceiling.clone();
            }
        }
    }
    if !derived_invokes_machines.is_empty() {
        for machine in &elaboration.module.machines {
            if derived_invokes_machines.contains(machine.id)
                && !machine.published_synchronous_entries.is_empty()
                && let Some(Some(entry)) = machine_envelopes.get_mut(machine.id)
            {
                for &service_id in &machine.published_synchronous_entries {
                    let inv = terminal_psi::TerminalCallableInvocation::Service(service_id);
                    if !entry.envelope.invocations.contains(&inv) {
                        entry.envelope.invocations.push(inv);
                    }
                }
                entry.envelope.invocations.sort_unstable();
                entry.envelope.invocations.dedup();
            }
        }

        // Follow callable parameters through block arguments and direct calls.
        // Public and private bodies publish the same inferred invocation row.
        let mut machine_param_origins: Vec<(
            MachineId,
            Vec<(semantic_vocabulary::ValueId, Vec<u32>)>,
        )> = Vec::new();
        for machine in &elaboration.module.machines {
            if !inferred_callable_parameters.contains(machine.id)
                || !machine.contract.parameters.iter().any(|parameter| {
                    matches!(
                        parameter.scalar_type,
                        semantic_vocabulary::ScalarType::Callable(_)
                    )
                })
            {
                continue;
            }
            let scalar_coords: Vec<u32> = if machine.contract.parameter_order.is_empty() {
                (0..machine.contract.parameters.len() as u32).collect()
            } else {
                machine
                    .contract
                    .parameter_order
                    .iter()
                    .enumerate()
                    .filter_map(|(coord, kind)| {
                        matches!(kind, terminal_psi::BoundaryParameterKind::Scalar)
                            .then_some(coord as u32)
                    })
                    .collect()
            };
            let mut origins: Vec<(semantic_vocabulary::ValueId, Vec<u32>)> = Vec::new();
            for (param, &coord) in machine.contract.parameters.iter().zip(scalar_coords.iter()) {
                if matches!(
                    param.scalar_type,
                    semantic_vocabulary::ScalarType::Callable(_)
                ) {
                    origins.push((param.id, vec![coord]));
                }
            }
            let mut flow_changed = true;
            while flow_changed {
                flow_changed = false;
                for block in &machine.blocks {
                    let mut succs: Vec<(
                        semantic_vocabulary::BlockId,
                        &[semantic_vocabulary::ValueId],
                    )> = Vec::new();
                    match &block.terminator {
                        terminal_psi::Terminator::Jump {
                            target, arguments, ..
                        } => succs.push((*target, arguments.as_slice())),
                        terminal_psi::Terminator::Conditional {
                            when_true,
                            when_false,
                            ..
                        } => {
                            succs.push((when_true.target, when_true.arguments.as_slice()));
                            succs.push((when_false.target, when_false.arguments.as_slice()));
                        }
                        _ => {}
                    }
                    for (target_id, edge_args) in succs {
                        let Some(target_block) = machine.block(&target_id) else {
                            continue;
                        };
                        for (&arg_val, target_param) in
                            edge_args.iter().zip(target_block.parameters.iter())
                        {
                            let Some(src_coords) = origins
                                .iter()
                                .find(|(value_id, _)| *value_id == arg_val)
                                .map(|(_, coords)| coords.clone())
                            else {
                                continue;
                            };
                            if let Some((_, dst_coords)) = origins
                                .iter_mut()
                                .find(|(value_id, _)| *value_id == target_param.id)
                            {
                                for coord in src_coords {
                                    if !dst_coords.contains(&coord) {
                                        dst_coords.push(coord);
                                        flow_changed = true;
                                    }
                                }
                            } else {
                                origins.push((target_param.id, src_coords));
                                flow_changed = true;
                            }
                        }
                    }
                }
            }
            machine_param_origins.push((machine.id, origins));
        }

        let mut param_inv_changed = true;
        while param_inv_changed {
            param_inv_changed = false;
            let snapshot_envelopes = machine_envelopes.map(|_, entry| {
                entry
                    .as_ref()
                    .into_iter()
                    .flat_map(|entry| &entry.envelope.invocations)
                    .filter_map(|inv| match inv {
                        terminal_psi::TerminalCallableInvocation::Parameter(coord) => Some(*coord),
                        _ => None,
                    })
                    .collect::<Vec<_>>()
            });
            for (machine_id, origins) in &machine_param_origins {
                let Some(machine) = elaboration.module.machine(*machine_id) else {
                    continue;
                };
                let mut added_coords: Vec<u32> = Vec::new();
                let mut record_val = |value_id: semantic_vocabulary::ValueId| {
                    if let Some((_, coords)) = origins.iter().find(|(id, _)| *id == value_id) {
                        for &coord in coords {
                            if !added_coords.contains(&coord) {
                                added_coords.push(coord);
                            }
                        }
                    }
                };
                for block in &machine.blocks {
                    for operation in &block.operations {
                        match &operation.kind {
                            terminal_psi::OperationKind::CallMachine { callee, .. } => {
                                record_val(*callee);
                            }
                            terminal_psi::OperationKind::Call {
                                callee, arguments, ..
                            }
                            | terminal_psi::OperationKind::CallUnit {
                                callee, arguments, ..
                            }
                            | terminal_psi::OperationKind::CallStructuralScalar {
                                callee,
                                arguments,
                                ..
                            }
                            | terminal_psi::OperationKind::CallStructuralWithScalarArguments {
                                callee,
                                arguments,
                                ..
                            } => {
                                if let Some(callee_coords) = snapshot_envelopes.get(*callee)
                                    && !callee_coords.is_empty()
                                    && let Some(callee_machine) =
                                        elaboration.module.machine(*callee)
                                {
                                    for &callee_coord in callee_coords {
                                        let scalar_pos = callee_machine
                                            .contract
                                            .parameter_order
                                            .iter()
                                            .take(callee_coord as usize)
                                            .filter(|kind| {
                                                matches!(
                                                    kind,
                                                    terminal_psi::BoundaryParameterKind::Scalar
                                                )
                                            })
                                            .count();
                                        if let Some(&arg_val) = arguments.get(scalar_pos) {
                                            record_val(arg_val);
                                        }
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                }
                if !added_coords.is_empty()
                    && let Some(Some(entry)) = machine_envelopes.get_mut(machine.id)
                {
                    let before = entry.envelope.invocations.len();
                    for coord in added_coords {
                        let inv = terminal_psi::TerminalCallableInvocation::Parameter(coord);
                        if !entry.envelope.invocations.contains(&inv) {
                            entry.envelope.invocations.push(inv);
                        }
                    }
                    if entry.envelope.invocations.len() != before {
                        entry.envelope.invocations.sort_unstable();
                        entry.envelope.invocations.dedup();
                        param_inv_changed = true;
                    }
                }
            }
        }
    }

    Ok((machine_envelopes, callback_plans))
}
