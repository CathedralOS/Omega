//! Operational envelope inference, callback termination settlement, and ceiling verification.

use arena::IdTable;
use semantic_vocabulary::MachineId;
use source_declarations::{TerminationGuarantee, TerminationInterface};
use terminal_check_tables::{Checked, Construct};
use terminal_psi::TerminalCallableTermination;

use super::call_collector::{CallCollector, Use, callable_at};
use super::policies::{KnownAxes, Policy, call_terminates, empty, union, union_services};
use super::{
    enclosing_authored_terminates, finite_reach, invocations, nested_in_generic_machine,
    static_callback_boolean_bounds, termination, unavailable,
};
use crate::body::{Body, CallTarget};
use crate::publication::identity as foreign;
use crate::publication::reach::{SourceEnvelope, SourceInvocation as Invocation};
use crate::read::Program;
use crate::source_state::signature::StateSignature;

impl Program<'_> {
    pub(in crate::read) fn signature_envelope(
        &self,
        context: MachineId,
        signature: &StateSignature,
    ) -> Checked<SourceEnvelope> {
        let authored = self
            .typed
            .signature_invokes
            .span(signature.invokes)
            .ok_or_else(|| foreign(context, "callable invocation permission span is stale"))?;
        let parameters = self
            .typed
            .state_parameters
            .span(signature.parameters)
            .ok_or_else(|| foreign(context, "callable parameter permission span is stale"))?;
        Ok(SourceEnvelope {
            service_reach: finite_reach(self.typed, context, signature.service_reach_row)?,
            invocations: invocations(self.typed, context, authored, parameters)?,
            suspends: signature.suspends,
            blocks: signature.blocks,
            termination: termination(context, &signature.termination_guarantee)?,
        })
    }

    /// Keep the original bounds on the published machine. The working signature
    /// also carries inferred axes for calls whose service reach is still open.
    pub(crate) fn declared_operational_ceilings(
        &self,
        id: MachineId,
    ) -> Option<crate::body::OperationalCeilings> {
        let policy = self.declared_envelope_policies.get(id)?.as_ref()?;
        let relax = self
            .binder_operational_relaxations
            .get(id)
            .copied()
            .unwrap_or([false, false]);
        Some(crate::body::OperationalCeilings {
            suspension: if relax[0] && policy.suspends == Some(true) {
                None
            } else {
                policy.suspends
            },
            blocking: if relax[1] && policy.blocks == Some(true) {
                None
            } else {
                policy.blocks
            },
            must_suspend: false,
            must_block: false,
            must_crash: false,
        })
    }

    /// Compute which closed callback specializations authored `terminates`
    /// (directly or via their enclosing generic) and which must downgrade to
    /// no guarantee because an invoked or forwarded callback does not publish
    /// `terminates`.
    fn callback_termination_downgrades<'a>(
        &self,
        calls: &IdTable<MachineId, CallCollector<'a>>,
    ) -> (
        IdTable<MachineId, bool>,
        IdTable<MachineId, bool>,
        IdTable<MachineId, bool>,
    ) {
        let has_binder_instance = self.symbols.map(|_id, symbol| {
            let Ok(Some(instance)) = self.typed.machine_instantiation(*symbol) else {
                return false;
            };
            !self
                .typed
                .expression_table
                .static_machine_application_bindings(instance.binding_application())
                .is_empty()
        });
        let any_binder = has_binder_instance.values().any(|&flag| flag);
        let reaches_unranked_cycle = if any_binder {
            let unranked = self.symbols.map(|_id, symbol| {
                self.typed
                    .machine_by_symbol(*symbol)
                    .is_some_and(|machine| {
                        machine.termination_plan.implementation_witness.is_none()
                    })
            });
            Some(compute_reaches_unranked_cycle(&unranked, |id| {
                calls
                    .get(id)
                    .into_iter()
                    .flat_map(|uses| uses.sites.iter())
                    .filter_map(|site| match *site.target {
                        CallTarget::Machine(target) => Some(target),
                        _ => None,
                    })
            }))
        } else {
            None
        };
        let authored_terminates = self.symbols.map(|id, symbol| {
            let direct = if let Some(machine) = self.typed.machine_by_symbol(*symbol) {
                matches!(
                    machine.termination_plan.interface,
                    TerminationInterface::Published(TerminationGuarantee::Terminates { .. })
                )
            } else {
                self.callables
                    .envelopes
                    .get(id)
                    .and_then(Option::as_ref)
                    .is_some_and(|envelope| {
                        matches!(
                            envelope.termination,
                            TerminalCallableTermination::Terminates { .. }
                        )
                    })
            };
            let is_binder = has_binder_instance.get(id) == Some(&true);
            let callback_only_opt_out = is_binder
                && reaches_unranked_cycle
                    .as_ref()
                    .and_then(|table| table.get(id))
                    != Some(&true)
                && calls.get(id).is_some_and(|uses| {
                    uses.sites.iter().any(|site| {
                        site.static_binding.is_some() || !site.forwarded_binders.is_empty()
                    })
                });
            direct
                || callback_only_opt_out
                || ((is_binder || nested_in_generic_machine(self.typed, *symbol))
                    && enclosing_authored_terminates(self.typed, *symbol))
        });
        let downgraded =
            compute_callback_downgrades(&has_binder_instance, &authored_terminates, |caller| {
                calls
                    .get(caller)
                    .into_iter()
                    .flat_map(|uses| &uses.sites)
                    .filter_map(|site| {
                        let CallTarget::Machine(callee) = *site.target else {
                            return None;
                        };
                        let is_static_binding = site.static_binding.is_some();
                        (is_static_binding || !site.forwarded_binders.is_empty()).then_some(
                            CallbackDependency {
                                callee,
                                is_static_binding,
                            },
                        )
                    })
            });
        (has_binder_instance, authored_terminates, downgraded)
    }

    /// Settle `Signature::termination` on closed callback specializations
    /// before call-component cycle checks run, so a silent or divergent
    /// callback downgrades a premised specialization to no guarantee instead
    /// of being rejected as an unranked `terminates` cycle.
    pub(crate) fn settle_callback_termination_signatures(
        &mut self,
        bodies: &IdTable<MachineId, Body>,
    ) -> Checked<()> {
        let mut calls = IdTable::default();
        for (id, _) in self.symbols.iter() {
            let signature = self
                .signatures
                .get(id)
                .ok_or_else(|| foreign(id, "callable has no retained signature"))?;
            let body = terminal_check_tables::row(bodies, id, id, Construct::Machine)?;
            calls.push(CallCollector::for_body(id, signature, body, &self.records)?);
        }
        let (has_binder_instance, authored_terminates, downgraded) =
            self.callback_termination_downgrades(&calls);
        for (id, is_downgraded) in downgraded.iter() {
            if *is_downgraded && authored_terminates.get(id) == Some(&true) {
                self.signatures
                    .get_mut(id)
                    .ok_or_else(|| foreign(id, "downgraded termination lost its signature"))?
                    .termination = crate::body::Termination::Silent;
            } else if !*is_downgraded
                && authored_terminates.get(id) == Some(&true)
                && (has_binder_instance.get(id) == Some(&true)
                    || self
                        .symbols
                        .get(id)
                        .is_some_and(|symbol| nested_in_generic_machine(self.typed, *symbol)))
            {
                self.signatures
                    .get_mut(id)
                    .ok_or_else(|| foreign(id, "nested termination lost its signature"))?
                    .termination = crate::body::Termination::Promised;
            }
        }
        Ok(())
    }

    pub(crate) fn finish_operational_envelopes(
        &mut self,
        bodies: &IdTable<MachineId, Body>,
        components: &crate::components::Components,
    ) -> Checked<()> {
        let declaration_policies = self.declaration_policies()?;
        let mut abstract_requirements = self.requirements.clone();
        abstract_requirements.sort_unstable();
        let mut known = IdTable::default();
        let mut policies = IdTable::default();
        let mut published = IdTable::default();
        let mut calls = IdTable::default();
        for (id, symbol) in self.symbols.iter() {
            // A field borrow: the loop pushes into `declared_envelope_policies`.
            let signature = self
                .signatures
                .get(id)
                .ok_or_else(|| foreign(id, "callable has no retained signature"))?;
            let operational = signature.operational;
            let policy = if let Some(policy) = self
                .declared_envelope_policies
                .get(id)
                .and_then(Option::as_ref)
            {
                policy.clone()
            } else if let Some(machine) = self.typed.machine_by_symbol(*symbol) {
                let authored = self
                    .typed
                    .signature_invokes
                    .span(machine.invokes)
                    .ok_or_else(|| foreign(id, "named invocation permission span is stale"))?;
                let states = self
                    .typed
                    .machine_states
                    .span(machine.states)
                    .ok_or_else(|| foreign(id, "named callable has a stale state span"))?;
                let Some([state]) = states.as_array() else {
                    return Err(foreign(id, "named callable needs one exact entry state"));
                };
                let parameters = self
                    .typed
                    .state_parameters
                    .span(state.parameters)
                    .ok_or_else(|| foreign(id, "named callable has a stale parameter span"))?;
                let termination = match &machine.termination_plan.interface {
                    // A named machine's progress premises are its lowered
                    // contract's `termination_premises`; the callable catalog
                    // copies them into this envelope when it is published.
                    TerminationInterface::Published(TerminationGuarantee::Terminates {
                        premises,
                    }) if !premises.is_empty() => TerminalCallableTermination::Terminates {
                        premises: Vec::new(),
                    },
                    TerminationInterface::Published(guarantee) => termination(id, guarantee)?,
                    TerminationInterface::InternalDerived => {
                        TerminalCallableTermination::NotGuaranteed
                    }
                };
                Policy {
                    reach: crate::publication::reach::written_ceiling(self.typed, id, *symbol)?,
                    invokes: if !authored.is_empty() {
                        Some(invocations(self.typed, id, authored, parameters)?)
                    } else {
                        None
                    },
                    suspends: operational.suspension,
                    blocks: operational.blocking,
                    termination,
                }
            } else {
                let envelope = self
                    .callables
                    .envelopes
                    .get(id)
                    .and_then(Option::as_ref)
                    .ok_or_else(|| {
                        foreign(id, "abstract callable has no retained operational contract")
                    })?;
                Policy {
                    reach: Some(envelope.service_reach.clone()),
                    invokes: Some(envelope.invocations.clone()),
                    suspends: Some(envelope.suspends),
                    blocks: Some(envelope.blocks),
                    termination: envelope.termination.clone(),
                }
            };
            // Completion may run again after more callees are discovered.
            // Keep the original policy so a prior inference never becomes an
            // authored ceiling on that later pass.
            while self.declared_envelope_policies.len() < id.get() as usize {
                self.declared_envelope_policies.push(None);
            }
            let original = self
                .declared_envelope_policies
                .get_mut(id)
                .ok_or_else(|| foreign(id, "callable lost its source policy coordinate"))?;
            if original.is_none() {
                *original = Some(policy.clone());
            }
            let body = terminal_check_tables::row(bodies, id, id, Construct::Machine)?;
            let uses = CallCollector::for_body(id, signature, body, &self.records)?;
            known.push(if abstract_requirements.binary_search(&id).is_ok() {
                KnownAxes::of_policy(&policy)
            } else {
                KnownAxes::ALL
            });
            published.push(policy.initial());
            policies.push(policy);
            calls.push(uses);
        }
        // A closed specialization pays the selected worker's public bounds when
        // its body invokes or forwards a machine binder whose requirement allows
        // that axis (`[suspends, blocks, trap, abort]`). Keep the original
        // authored ceiling in `declared_envelope_policies` for the generic
        // template and its checker.
        let binder_bounds: IdTable<MachineId, Vec<(u32, [bool; 4])>> =
            self.symbols.map(|_id, symbol| {
                let Ok(Some(instance)) = self.typed.machine_instantiation(*symbol) else {
                    return Vec::new();
                };
                let bindings = self
                    .typed
                    .expression_table
                    .static_machine_application_bindings(instance.binding_application());
                bindings
                    .iter()
                    .enumerate()
                    .filter_map(|(position, binding)| {
                        let bound = self
                            .typed
                            .retained_static_machine_contract(binding.parameter)?
                            .signature();
                        let (crashes, _) = static_callback_boolean_bounds(self.typed, bound);
                        Some((
                            u32::try_from(position).ok()?,
                            [bound.suspends, bound.blocks, crashes[0], crashes[1]],
                        ))
                    })
                    .collect()
            });
        let allows = |id: MachineId, position: u32, axis: usize| -> bool {
            binder_bounds
                .get(id)
                .and_then(|rows| rows.iter().find(|&&(pos, _)| pos == position))
                .is_some_and(|&(_, flags)| flags[axis])
        };
        let mut binder_depends: IdTable<MachineId, [Vec<u32>; 4]> =
            self.symbols.map(|_, _| std::array::from_fn(|_| Vec::new()));
        let mut any_binder_depends = false;
        for (id, uses) in calls.iter() {
            for call in &uses.sites {
                if let Some(position) = call.static_binding {
                    for axis in 0..4 {
                        if allows(id, position, axis) {
                            let row = &mut binder_depends.get_mut(id).expect("machine row")[axis];
                            if !row.contains(&position) {
                                row.push(position);
                                any_binder_depends = true;
                            }
                        }
                    }
                }
            }
        }
        let machine_count = calls.len();
        let machine_slot = |id: MachineId| -> Option<usize> {
            usize::try_from(id.get().checked_sub(1)?)
                .ok()
                .filter(|&slot| slot < machine_count)
        };
        if any_binder_depends {
            let mut binder_edges: Vec<(usize, MachineId, u32, u32)> = Vec::new();
            for (caller_id, uses) in calls.iter() {
                for call in &uses.sites {
                    if call.forwarded_binders.is_empty() {
                        continue;
                    }
                    let CallTarget::Machine(callee) = call.target else {
                        continue;
                    };
                    let Some(callee_slot) = machine_slot(*callee) else {
                        continue;
                    };
                    for &(callee_pos, caller_pos) in call.forwarded_binders {
                        binder_edges.push((callee_slot, caller_id, callee_pos, caller_pos));
                    }
                }
            }
            if !binder_edges.is_empty() {
                binder_edges.sort_unstable();
                binder_edges.dedup();
                let mut binder_offsets = vec![0usize; machine_count + 1];
                for &(callee_slot, _, _, _) in &binder_edges {
                    binder_offsets[callee_slot + 1] += 1;
                }
                for slot in 0..machine_count {
                    binder_offsets[slot + 1] += binder_offsets[slot];
                }
                let binder_targets: Vec<(MachineId, u32, u32)> = binder_edges
                    .into_iter()
                    .map(|(_, caller_id, callee_pos, caller_pos)| {
                        (caller_id, callee_pos, caller_pos)
                    })
                    .collect();

                let mut in_worklist = vec![false; machine_count];
                let mut worklist = std::collections::VecDeque::with_capacity(machine_count);
                for (id, depends) in binder_depends.iter() {
                    if depends.iter().any(|axis| !axis.is_empty())
                        && let Some(slot) = machine_slot(id)
                    {
                        in_worklist[slot] = true;
                        worklist.push_back(id);
                    }
                }
                while let Some(callee_id) = worklist.pop_front() {
                    let Some(callee_slot) = machine_slot(callee_id) else {
                        continue;
                    };
                    in_worklist[callee_slot] = false;
                    let start = binder_offsets[callee_slot];
                    let end = binder_offsets[callee_slot + 1];
                    for &(caller_id, callee_pos, caller_pos) in &binder_targets[start..end] {
                        let Some(callee_depends) = binder_depends.get(callee_id) else {
                            continue;
                        };
                        let matching_axes = std::array::from_fn::<bool, 4, _>(|axis| {
                            callee_depends[axis].contains(&callee_pos)
                                && allows(caller_id, caller_pos, axis)
                        });
                        if !matching_axes.iter().any(|&matched| matched) {
                            continue;
                        }
                        let mut caller_grew = false;
                        let caller_row = binder_depends.get_mut(caller_id).expect("machine row");
                        for (axis, &matched) in matching_axes.iter().enumerate() {
                            if matched && !caller_row[axis].contains(&caller_pos) {
                                caller_row[axis].push(caller_pos);
                                caller_grew = true;
                            }
                        }
                        if caller_grew
                            && let Some(caller_slot) = machine_slot(caller_id)
                            && !in_worklist[caller_slot]
                        {
                            in_worklist[caller_slot] = true;
                            worklist.push_back(caller_id);
                        }
                    }
                }
            }
        }
        self.binder_operational_relaxations =
            binder_depends.map(|_, depends| [!depends[0].is_empty(), !depends[1].is_empty()]);
        self.binder_crash_relaxations =
            binder_depends.map(|_, depends| [!depends[2].is_empty(), !depends[3].is_empty()]);
        for (id, depends) in binder_depends.iter() {
            if depends[0].is_empty() && depends[1].is_empty() {
                continue;
            }
            let policy = policies
                .get_mut(id)
                .ok_or_else(|| foreign(id, "callable has no header policy"))?;
            if !depends[0].is_empty() && policy.suspends == Some(true) {
                policy.suspends = None;
            }
            if !depends[1].is_empty() && policy.blocks == Some(true) {
                policy.blocks = None;
            }
            let row = published
                .get_mut(id)
                .ok_or_else(|| foreign(id, "callable has no envelope row"))?;
            *row = policy.initial();
        }
        let mut body_to_decl_edges: Vec<(usize, semantic_vocabulary::ContractId)> = Vec::new();
        for (contract, _) in declaration_policies.iter() {
            if let Some(selection) = self
                .declarations
                .get(contract)
                .and_then(|declaration| declaration.selection.as_ref())
                && let Some(body_slot) = machine_slot(selection.body)
            {
                body_to_decl_edges.push((body_slot, contract));
            }
        }
        body_to_decl_edges.sort_unstable();
        body_to_decl_edges.dedup();
        let mut body_to_decl_offsets = vec![0usize; machine_count + 1];
        for &(body_slot, _) in &body_to_decl_edges {
            body_to_decl_offsets[body_slot + 1] += 1;
        }
        for slot in 0..machine_count {
            body_to_decl_offsets[slot + 1] += body_to_decl_offsets[slot];
        }
        let body_to_decl_contracts: Vec<semantic_vocabulary::ContractId> = body_to_decl_edges
            .into_iter()
            .map(|(_, contract)| contract)
            .collect();

        let mut reverse_caller_edges: Vec<(usize, MachineId)> = Vec::new();
        for (caller_id, uses) in calls.iter() {
            for invocation in &uses.sites {
                if let Some(required) = invocation.required_contract {
                    if let Some(selection) = self
                        .declarations
                        .get(required)
                        .and_then(|declaration| declaration.selection.as_ref())
                        && let Some(body_slot) = machine_slot(selection.body)
                    {
                        reverse_caller_edges.push((body_slot, caller_id));
                    }
                } else if let CallTarget::Machine(callee) = invocation.target
                    && let Some(callee_slot) = machine_slot(*callee)
                {
                    reverse_caller_edges.push((callee_slot, caller_id));
                }
            }
        }
        reverse_caller_edges.sort_unstable();
        reverse_caller_edges.dedup();
        let mut reverse_caller_offsets = vec![0usize; machine_count + 1];
        for &(callee_slot, _) in &reverse_caller_edges {
            reverse_caller_offsets[callee_slot + 1] += 1;
        }
        for slot in 0..machine_count {
            reverse_caller_offsets[slot + 1] += reverse_caller_offsets[slot];
        }
        let reverse_callers: Vec<MachineId> = reverse_caller_edges
            .into_iter()
            .map(|(_, caller_id)| caller_id)
            .collect();

        let evaluate_machine = |program: &Program<'_>,
                                id: MachineId,
                                uses: &CallCollector<'_>,
                                published: &mut IdTable<MachineId, SourceEnvelope>,
                                known: &mut IdTable<MachineId, KnownAxes>|
         -> Checked<bool> {
            let mut reached = empty();
            let mut reached_known = KnownAxes::ALL;
            reached.service_reach.clone_from(&uses.services);
            for invocation in &uses.sites {
                if let Some(required) = invocation.required_contract {
                    reached_known.intersect(program.declaration_axes(
                        id,
                        required,
                        &declaration_policies,
                        known,
                    )?);
                } else if let CallTarget::Machine(callee) = invocation.target {
                    reached_known.intersect(*known.get(*callee).ok_or_else(|| {
                        foreign(id, "callee lost its operational inference state")
                    })?);
                }
                let target_signature = program.source_call_signature(
                    id,
                    invocation.target,
                    invocation.required_contract,
                )?;
                let checked_callee_body = invocation.required_contract.is_none()
                    && matches!(
                        invocation.target,
                        CallTarget::Machine(callee)
                            if abstract_requirements.binary_search(callee).is_err()
                    );
                let envelope = if let Some(required) = invocation.required_contract {
                    let declaration = terminal_check_tables::row(
                        &program.declarations,
                        required,
                        id,
                        Construct::Machine,
                    )?;
                    &declaration.envelope
                } else {
                    match invocation.target {
                        CallTarget::Machine(callee) => {
                            terminal_check_tables::row(published, *callee, id, Construct::Machine)?
                        }
                        CallTarget::Selected { contract, .. } => {
                            &program
                                .callables
                                .contracts
                                .get(*contract)
                                .ok_or_else(|| {
                                    foreign(id, "invocation lost its retained callable contract")
                                })?
                                .envelope
                        }
                        CallTarget::Boundary { boundary, .. } => {
                            &program
                                .boundaries
                                .row(*boundary)
                                .ok_or_else(|| {
                                    foreign(id, "invocation lost its retained boundary contract")
                                })?
                                .envelope
                        }
                    }
                };
                union_services(&mut reached.service_reach, &envelope.service_reach);
                reached.suspends |= envelope.suspends;
                reached.blocks |= envelope.blocks;
                for target in &envelope.invocations {
                    match target {
                        Invocation::Service(service) => {
                            union(&mut reached.invocations, &[Invocation::Service(*service)])
                        }
                        Invocation::Parameter(_) | Invocation::ProjectedParameter { .. } => {
                            let (position, suffix) =
                                target.parameter_path().expect("parameter invocation");
                            let source_position = target_signature
                                .source_parameter_position(position as usize)
                                .ok_or_else(|| {
                                    foreign(id, "invocation permission names no runtime formal")
                                })?;
                            let actual =
                                invocation.arguments.get(source_position).ok_or_else(|| {
                                    foreign(id, "invocation permission lost its exact actual")
                                })?;
                            // An actual that joins several callable
                            // formals hands the callee each of them.
                            let forwarded: Vec<_> = invocation
                                .parameter_arguments
                                .iter()
                                .filter(|(argument, _)| *argument == source_position)
                                .map(|(_, parameter)| {
                                    let borrowed = target_signature
                                        .borrowed
                                        .iter()
                                        .any(|formal| formal.position == source_position);
                                    parameter.invocation(suffix, borrowed).ok_or_else(|| {
                                        foreign(
                                            id,
                                            "the invocation path does not reach the borrowed callable",
                                        )
                                    })
                                })
                                .collect::<Checked<_>>()?;
                            if !forwarded.is_empty() {
                                union(&mut reached.invocations, &forwarded);
                                continue;
                            }
                            let contract = callable_at(&program.records, actual.result, suffix)
                                .ok_or_else(|| {
                                    foreign(
                                        id,
                                        "invocation permission selects no callable in its actual",
                                    )
                                })?;
                            let actual =
                                program.callables.contracts.get(contract).ok_or_else(|| {
                                    foreign(id, "invoked actual has no retained callable contract")
                                })?;
                            union_services(
                                &mut reached.service_reach,
                                &actual.envelope.service_reach,
                            );
                            reached.suspends |= actual.envelope.suspends;
                            reached.blocks |= actual.envelope.blocks;
                            for dependency in &actual.envelope.invocations {
                                match dependency {
                                    Invocation::Service(service) => union(
                                        &mut reached.invocations,
                                        &[Invocation::Service(*service)],
                                    ),
                                    Invocation::Parameter(_)
                                    | Invocation::ProjectedParameter { .. } => {
                                        // A checked callee body already mapped any nested
                                        // parameter invocation of this actual at its own call
                                        // site into `envelope.invocations` and
                                        // `envelope.service_reach`. Only bodyless targets
                                        // lack that mapping.
                                        if !checked_callee_body {
                                            return Err(unavailable(
                                                id,
                                                "nested invocation permission needs the invocation's exact actual mapping",
                                            ));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                for parameter in &invocation.selected_parameters {
                    let selection = parameter.invocation(&[], false).ok_or_else(|| {
                        foreign(id, "the selected reference has no callable value")
                    })?;
                    union(&mut reached.invocations, &[selection]);
                }
            }
            let policy = policies
                .get(id)
                .ok_or_else(|| foreign(id, "callable has no header policy"))?;
            let next_known = if abstract_requirements.binary_search(&id).is_ok() {
                KnownAxes::of_policy(policy)
            } else {
                reached_known.with_policy(policy)
            };
            let mut machine_changed = false;
            let previous_known = known
                .get_mut(id)
                .ok_or_else(|| foreign(id, "callable lost its operational inference state"))?;
            if *previous_known != next_known {
                *previous_known = next_known;
                machine_changed = true;
            }
            let next = policy.complete(reached);
            let previous = published
                .get_mut(id)
                .ok_or_else(|| foreign(id, "callable has no envelope row"))?;
            if *previous != next {
                *previous = next;
                machine_changed = true;
            }
            Ok(machine_changed)
        };

        let mut in_worklist = vec![false; machine_count];
        let mut worklist = std::collections::VecDeque::with_capacity(machine_count);
        for (id, uses) in calls.iter() {
            if evaluate_machine(self, id, uses, &mut published, &mut known)?
                && let Some(slot) = machine_slot(id)
            {
                let d_start = body_to_decl_offsets[slot];
                let d_end = body_to_decl_offsets[slot + 1];
                for &contract in &body_to_decl_contracts[d_start..d_end] {
                    if let Some(policy) = declaration_policies.get(contract)
                        && let Some(declaration) = self.declarations.get_mut(contract)
                        && let Some(reached) = published.get(id)
                    {
                        declaration.envelope = policy.complete(reached.clone());
                    }
                }
                let r_start = reverse_caller_offsets[slot];
                let r_end = reverse_caller_offsets[slot + 1];
                for &caller_id in &reverse_callers[r_start..r_end] {
                    if let Some(caller_slot) = machine_slot(caller_id)
                        && !in_worklist[caller_slot]
                    {
                        in_worklist[caller_slot] = true;
                        worklist.push_back(caller_id);
                    }
                }
            }
        }
        for (contract, policy) in declaration_policies.iter() {
            let declaration = self.declarations.get_mut(contract).ok_or_else(|| {
                foreign(
                    MachineId::new(1).expect("nonzero diagnostic"),
                    "public contract lost its selection coordinate",
                )
            })?;
            let Some(selection) = &declaration.selection else {
                continue;
            };
            let body = selection.body;
            let reached = published
                .get(body)
                .ok_or_else(|| {
                    foreign(
                        selection.caller,
                        "selected public contract has no actual body envelope",
                    )
                })?
                .clone();
            let next = policy.complete(reached);
            let previous = &mut declaration.envelope;
            if *previous != next {
                *previous = next;
                if let Some(body_slot) = machine_slot(body) {
                    let r_start = reverse_caller_offsets[body_slot];
                    let r_end = reverse_caller_offsets[body_slot + 1];
                    for &caller_id in &reverse_callers[r_start..r_end] {
                        if let Some(caller_slot) = machine_slot(caller_id)
                            && !in_worklist[caller_slot]
                        {
                            in_worklist[caller_slot] = true;
                            worklist.push_back(caller_id);
                        }
                    }
                }
            }
        }
        while let Some(id) = worklist.pop_front() {
            let Some(slot) = machine_slot(id) else {
                continue;
            };
            in_worklist[slot] = false;
            let Some(uses) = calls.get(id) else {
                continue;
            };
            if evaluate_machine(self, id, uses, &mut published, &mut known)? {
                let d_start = body_to_decl_offsets[slot];
                let d_end = body_to_decl_offsets[slot + 1];
                for &contract in &body_to_decl_contracts[d_start..d_end] {
                    if let Some(policy) = declaration_policies.get(contract)
                        && let Some(declaration) = self.declarations.get_mut(contract)
                        && let Some(reached) = published.get(id)
                    {
                        declaration.envelope = policy.complete(reached.clone());
                    }
                }
                let r_start = reverse_caller_offsets[slot];
                let r_end = reverse_caller_offsets[slot + 1];
                for &caller_id in &reverse_callers[r_start..r_end] {
                    if let Some(caller_slot) = machine_slot(caller_id)
                        && !in_worklist[caller_slot]
                    {
                        in_worklist[caller_slot] = true;
                        worklist.push_back(caller_id);
                    }
                }
            }
        }
        // Public invocation contracts must be finite at publication. An open
        // static requirement elsewhere in the body graph is independent.
        for (contract, declaration) in self.declarations.iter() {
            if let Some(selection) = &declaration.selection
                && !self
                    .declaration_axes(selection.caller, contract, &declaration_policies, &known)?
                    .is_complete()
            {
                return Err(unavailable(
                    selection.caller,
                    "selected public contract depends on an unknown operational bound of its implementation",
                ));
            }
        }
        // The completed envelopes are carried into Terminal Psi. Its checker
        // validates acknowledgements, source positions and suspension evidence
        // on the actual emitted calls.
        // A private body's progress belongs to this checked closure. Its
        // ranked cycles still owe their comparisons; a silent exported,
        // generic, or selected requirement cannot borrow that private evidence.
        let has_own_callback_binder = |id: MachineId, symbol: symbols::SymbolHandle| -> bool {
            let parent = self.typed.symbols.get(symbol).parent;
            let nested_in_machine = parent.is_valid()
                && self.typed.symbols.get(parent).kind == symbols::SymbolKind::Machine;
            if nested_in_machine {
                return false;
            }
            binder_bounds.get(id).is_some_and(|rows| !rows.is_empty())
                || self
                    .static_reach_parameters
                    .iter()
                    .any(|row| row.owner == id)
        };
        let private = self.symbols.map(|id, symbol| {
            !self.is_requirement_machine(id)
                && !has_own_callback_binder(id, *symbol)
                && self
                    .typed
                    .machine_by_symbol(*symbol)
                    .is_some_and(|machine| !machine.is_public && machine.body_is_present)
        });
        // A generic check form authoring `terminates` may invoke a silent
        // static callback requirement (recording a binder premise), or a
        // generic helper that itself authors `terminates`.
        let is_binder_termination_premise = |caller: MachineId, invocation: &Use<'_>| -> bool {
            let CallTarget::Machine(callee) = invocation.target else {
                return false;
            };
            if invocation.required_contract.is_some() {
                return false;
            }
            self.static_reach_parameters
                .iter()
                .any(|row| row.owner == caller && row.requirement == *callee)
                || (self.requirement_ids.contains(*callee)
                    && self
                        .static_reach_parameters
                        .iter()
                        .any(|row| row.requirement == *callee))
        };
        // A closed specialization authoring `terminates` discharges its binder
        // premises when every invoked/forwarded callback publishes `terminates`;
        // a silent selection keeps the specialization admissible with no
        // guarantee (termination.md).
        let (has_binder_instance, authored_terminates, downgraded_termination) =
            self.callback_termination_downgrades(&calls);
        for (id, downgraded) in downgraded_termination.iter() {
            if *downgraded && authored_terminates.get(id) == Some(&true) {
                published
                    .get_mut(id)
                    .ok_or_else(|| foreign(id, "downgraded termination subject has no row"))?
                    .termination = TerminalCallableTermination::NotGuaranteed;
                self.signatures
                    .get_mut(id)
                    .ok_or_else(|| foreign(id, "downgraded termination lost its signature"))?
                    .termination = crate::body::Termination::Silent;
            } else if !*downgraded
                && authored_terminates.get(id) == Some(&true)
                && (has_binder_instance.get(id) == Some(&true)
                    || self
                        .symbols
                        .get(id)
                        .is_some_and(|symbol| nested_in_generic_machine(self.typed, *symbol)))
                && (matches!(
                    policies.get(id).map(|policy| &policy.termination),
                    Some(TerminalCallableTermination::Terminates { .. })
                ) || !components.reaches_unranked_cycle(crate::components::index(id)))
            {
                published
                    .get_mut(id)
                    .ok_or_else(|| foreign(id, "nested termination subject has no row"))?
                    .termination = TerminalCallableTermination::Terminates {
                    premises: Vec::new(),
                };
                self.signatures
                    .get_mut(id)
                    .ok_or_else(|| foreign(id, "nested termination lost its signature"))?
                    .termination = crate::body::Termination::Promised;
            }
        }
        let mut local_termination = policies.map(|id, policy| {
            if downgraded_termination.get(id) == Some(&true) {
                return false;
            }
            matches!(
                policy.termination,
                TerminalCallableTermination::Terminates { .. }
            ) || matches!(
                published.get(id).map(|envelope| &envelope.termination),
                Some(TerminalCallableTermination::Terminates { .. })
            ) || (private.get(id) == Some(&true)
                && !components.reaches_unranked_cycle(crate::components::index(id)))
        });
        // Callee components are settled first. A ranked cycle may assume its
        // own progress only while every member and outgoing call supports it.
        for (members, _) in components.callee_first() {
            let mut complete = true;
            for &id in members {
                let uses = calls
                    .get(id)
                    .ok_or_else(|| foreign(id, "progress subject has no invocation row"))?;
                // Only an authored promise has its callees' progress premises
                // covered at each call; a derived one cannot assume them.
                let authored = matches!(
                    policies.get(id).map(|policy| &policy.termination),
                    Some(TerminalCallableTermination::Terminates { .. })
                );
                if local_termination.get(id) != Some(&true)
                    || !uses.sites.iter().all(|invocation| {
                        (call_terminates(self, invocation, &local_termination)
                            && (authored || !self.has_progress_premises(invocation)))
                            || is_binder_termination_premise(id, invocation)
                    })
                {
                    complete = false;
                    break;
                }
            }
            if !complete {
                for &id in members {
                    if private.get(id) == Some(&true)
                        && !matches!(
                            policies.get(id).map(|policy| &policy.termination),
                            Some(TerminalCallableTermination::Terminates { .. })
                        )
                    {
                        *local_termination
                            .get_mut(id)
                            .ok_or_else(|| foreign(id, "termination subject has no row"))? = false;
                    }
                }
            }
        }
        for (id, eligible) in private.iter() {
            if *eligible && local_termination.get(id) == Some(&true) {
                published
                    .get_mut(id)
                    .ok_or_else(|| foreign(id, "private progress subject has no envelope"))?
                    .termination = TerminalCallableTermination::Terminates {
                    premises: Vec::new(),
                };
            }
        }
        let mut checking_envelopes = IdTable::default();
        for (id, envelope) in published.iter() {
            if matches!(
                envelope.termination,
                TerminalCallableTermination::Terminates { .. }
            ) && let Some(invocation) = calls
                .get(id)
                .ok_or_else(|| foreign(id, "termination subject has no invocations"))?
                .sites
                .iter()
                .find(|invocation| {
                    !call_terminates(self, invocation, &local_termination)
                        && !is_binder_termination_premise(id, invocation)
                })
            {
                return Err(self.nonterminating_call(id, invocation));
            }
            let complete = *known
                .get(id)
                .ok_or_else(|| foreign(id, "callable lost its operational inference state"))?;
            // An inferred boolean is useful even when an unrelated reach axis
            // remains open. Never turn that partial result into a full envelope.
            let signature = self
                .signatures
                .get_mut(id)
                .ok_or_else(|| foreign(id, "callable lost its retained signature"))?;
            if complete.suspends {
                signature.operational.suspension = Some(envelope.suspends);
            }
            if complete.blocks {
                signature.operational.blocking = Some(envelope.blocks);
            }
            checking_envelopes.push(
                (!complete.is_complete()
                    && complete.invokes
                    && complete.suspends
                    && complete.blocks)
                    .then(
                        || crate::callables::static_contracts::StaticSourceEnvelope {
                            service_reach: if complete.reach {
                                crate::callables::static_contracts::SourceServiceCeiling::Closed(
                                    envelope.service_reach.clone(),
                                )
                            } else {
                                crate::callables::static_contracts::SourceServiceCeiling::Open
                            },
                            invocations: envelope.invocations.clone(),
                            suspends: envelope.suspends,
                            blocks: envelope.blocks,
                            termination: envelope.termination.clone(),
                        },
                    ),
            );
            if !complete.is_complete() {
                continue;
            }
            self.callables
                .bind_machine_envelope(id, envelope.clone())
                .map_err(|reason| foreign(id, reason))?;
        }
        self.checking_envelopes = checking_envelopes;
        Ok(())
    }
}

#[derive(Clone, Copy)]
struct CallbackDependency {
    callee: MachineId,
    is_static_binding: bool,
}

struct CallbackCaller {
    caller: MachineId,
    previous: usize,
}

/// Static calls need a published guarantee. Forwarded binders only carry
/// a downgrade from a callee. If no static call loses its guarantee, skip
/// building reverse links entirely.
fn compute_callback_downgrades<Dependencies: Iterator<Item = CallbackDependency>>(
    binders: &IdTable<MachineId, bool>,
    authored_terminates: &IdTable<MachineId, bool>,
    dependencies: impl Fn(MachineId) -> Dependencies,
) -> IdTable<MachineId, bool> {
    let mut seed_count = 0;
    let mut link_count = 0;
    let mut downgraded = binders.map(|caller, &is_binder| {
        if !is_binder {
            return false;
        }
        let mut caller_links = 0;
        for dependency in dependencies(caller) {
            if dependency.is_static_binding
                && authored_terminates.get(dependency.callee) != Some(&true)
            {
                seed_count += 1;
                return true;
            }
            if binders.get(dependency.callee) == Some(&true) {
                caller_links += 1;
            }
        }
        link_count += caller_links;
        false
    });
    if seed_count == 0 || link_count == 0 {
        return downgraded;
    }

    // Every additional queued machine needs a distinct incoming link.
    // Handles are one-based, so a zero-filled row has no callers.
    let mut pending = Vec::with_capacity(binders.len().min(seed_count + link_count));
    let mut first_caller = binders.map(|_, _| 0usize);
    let mut links = Vec::with_capacity(link_count);
    for (caller, &is_binder) in binders.iter() {
        if !is_binder {
            continue;
        }
        if downgraded.get(caller) == Some(&true) {
            pending.push(caller);
            continue;
        }
        for dependency in dependencies(caller) {
            if binders.get(dependency.callee) == Some(&true) {
                let first = first_caller
                    .get_mut(dependency.callee)
                    .expect("binder has a caller row");
                links.push(CallbackCaller {
                    caller,
                    previous: *first,
                });
                *first = links.len();
            }
        }
    }

    let mut head = 0;
    while head < pending.len() {
        let callee = pending[head];
        head += 1;
        let mut link = *first_caller
            .get(callee)
            .expect("queued binder has a caller row");
        while let Some(index) = link.checked_sub(1) {
            let edge = &links[index];
            let marked = downgraded
                .get_mut(edge.caller)
                .expect("binder has a termination row");
            if !*marked {
                *marked = true;
                pending.push(edge.caller);
            }
            link = edge.previous;
        }
    }
    downgraded
}

/// Return whether each machine can reach any unranked machine that lies on a
/// call cycle. A callback-instantiated wrapper that enters an unranked loop
/// helper must not be promoted to `terminates` via `callback_only_opt_out`.
fn compute_reaches_unranked_cycle<Callees: IntoIterator<Item = MachineId>>(
    unranked: &IdTable<MachineId, bool>,
    direct_callees: impl Fn(MachineId) -> Callees,
) -> IdTable<MachineId, bool> {
    let mut reaches = unranked.map(|_, _| false);
    if !unranked.values().any(|&flag| flag) {
        return reaches;
    }

    // Machine IDs form a dense run, which can start above one.
    let first = unranked
        .keys()
        .next()
        .expect("at least one unranked machine");
    let count = unranked.len();
    let mut offsets = Vec::with_capacity(count + 1);
    let mut targets = Vec::new();
    let mut has_self_loop = vec![false; count];
    offsets.push(0);
    for (caller, id) in unranked.keys().enumerate() {
        let start = targets.len();
        for callee in direct_callees(id) {
            if unranked.get(callee).is_some() {
                let target = (callee.get() - first.get()) as usize;
                if target == caller {
                    has_self_loop[caller] = true;
                } else {
                    targets.push(target);
                }
            }
        }
        if targets.len() - start > 1 {
            targets[start..].sort_unstable();
            let mut write = start + 1;
            for read in (start + 1)..targets.len() {
                if targets[read] != targets[write - 1] {
                    targets[write] = targets[read];
                    write += 1;
                }
            }
            targets.truncate(write);
        }
        offsets.push(targets.len());
    }

    // Discovery numbers start at one. Zero means unseen in discovery and
    // off the active stack in lowlink. Each node is discovered exactly once.
    let mut discovery = vec![0u32; count];
    let mut lowlink = vec![0u32; count];
    let mut active = Vec::with_capacity(count);
    let mut visited = 0;
    let mut dfs = Vec::new();
    let unranked = unranked.values().as_slice();
    for root in 0..count {
        if discovery[root] != 0 {
            continue;
        }
        visited += 1;
        discovery[root] = visited;
        lowlink[root] = visited;
        active.push(root);
        dfs.push((root, offsets[root]));

        while let Some((node, edge)) = dfs.last_mut() {
            let node = *node;
            if *edge < offsets[node + 1] {
                let target = targets[*edge];
                *edge += 1;
                if discovery[target] == 0 {
                    visited += 1;
                    discovery[target] = visited;
                    lowlink[target] = visited;
                    active.push(target);
                    dfs.push((target, offsets[target]));
                } else if lowlink[target] != 0 {
                    lowlink[node] = lowlink[node].min(discovery[target]);
                }
                continue;
            }

            dfs.pop();
            if let Some(&(parent, _)) = dfs.last() {
                lowlink[parent] = lowlink[parent].min(lowlink[node]);
            }
            if lowlink[node] != discovery[node] {
                continue;
            }

            // Tarjan settles callees first. Internal edges still read false
            // until we publish the result to all members of this component.
            let start = active
                .iter()
                .rposition(|&member| member == node)
                .expect("component root is on the active stack");
            let members = &active[start..];
            let settled = reaches.values().as_slice();
            let found = members.iter().any(|&member| {
                (unranked[member] && (members.len() > 1 || has_self_loop[member]))
                    || targets[offsets[member]..offsets[member + 1]]
                        .iter()
                        .any(|&target| settled[target])
            });
            for &member in members {
                lowlink[member] = 0;
                if found {
                    let id = reaches
                        .identity_at(member)
                        .expect("active machine has a row");
                    *reaches.get_mut(id).expect("machine belongs to this table") = true;
                }
            }
            active.truncate(start);
        }
    }
    reaches
}

impl Program<'_> {
    /// Names the promising machine and the callee that may not terminate,
    /// and points at the promising machine, so the author knows which header
    /// needs `terminates?` (`wiki/spec/language/termination.md`: a callee
    /// with `terminates?` must be "covered by the caller's `terminates?`").
    fn nonterminating_call(
        &self,
        caller: MachineId,
        invocation: &Use<'_>,
    ) -> terminal_check_tables::Refusal {
        const RULE: &str = "termination promise invokes a callable without a termination guarantee";
        let name = |machine: MachineId| {
            self.symbols
                .get(machine)
                .copied()
                .filter(|symbol| symbol.is_valid())
                .map(|symbol| (symbol, self.typed.symbols.display_path(symbol, "::")))
        };
        let refuse = |detail: String| {
            terminal_check_tables::Refusal::at(
                terminal_check_tables::RefusalReason::ExceededCeiling(
                    terminal_check_tables::contracts::CeilingAxis::Termination,
                ),
                terminal_check_tables::RefusalSite::Machine(caller, Construct::Machine),
                detail,
            )
        };
        let Some((symbol, promising)) = name(caller) else {
            return refuse(RULE.to_owned());
        };
        let callee = match invocation.target {
            CallTarget::Machine(machine) => name(*machine).map_or_else(
                || String::from("a machine"),
                |(_, callee)| format!("`{callee}`"),
            ),
            CallTarget::Selected { .. } => String::from("a selected implementation"),
            CallTarget::Boundary { .. } => String::from("a boundary service"),
        };
        refuse(format!(
            "{RULE}: machine `{promising}` guarantees termination but calls {callee}, \
             which does not; declare `terminates?` on `{promising}`"
        ))
        .with_source_span(self.declared_at(symbol).span())
    }
}

impl Program<'_> {
    /// Whether a call's callee publishes progress premises its termination
    /// depends on (termination.md, "Opaque progress profiles").
    fn has_progress_premises(&self, invocation: &Use<'_>) -> bool {
        invocation.required_contract.is_none()
            && matches!(invocation.target, CallTarget::Machine(callee)
            if self.signatures.get(*callee).is_some_and(|signature| {
                !signature.termination_premises.is_empty()
            }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn machine(raw: u64) -> MachineId {
        MachineId::new(raw).unwrap()
    }

    #[test]
    fn callback_downgrades_propagate_through_a_cycle_with_a_missing_selection() {
        let ids = [41, 42, 43, 44, 45, 46, 47].map(machine);
        let binders = IdTable::from_rows(
            ids.into_iter()
                .zip([true, true, true, true, true, false, true]),
        )
        .unwrap();
        let authored = IdTable::from_rows(
            ids.into_iter()
                .zip([true, true, true, true, true, true, false]),
        )
        .unwrap();
        let selected = |callee| CallbackDependency {
            callee,
            is_static_binding: true,
        };
        let forwarded = |callee| CallbackDependency {
            callee,
            is_static_binding: false,
        };
        let missing = machine(48);
        let edges: [&[CallbackDependency]; 7] = [
            &[forwarded(ids[1]), forwarded(ids[1])],
            &[forwarded(ids[0]), selected(ids[2])],
            &[selected(missing)],
            &[forwarded(missing), forwarded(ids[4])],
            &[forwarded(ids[3]), forwarded(ids[6])],
            &[selected(ids[2])],
            &[],
        ];
        let downgraded = compute_callback_downgrades(&binders, &authored, |id| {
            edges[(id.get() - ids[0].get()) as usize].iter().copied()
        });
        assert_eq!(
            downgraded.values().as_slice(),
            [true, true, true, false, false, false, false]
        );
    }

    #[test]
    fn callback_downgrades_match_repeated_scans() {
        // Each of the four arcs can be absent, forwarded, or statically bound.
        let ids = [1, 2, 3].map(machine);
        let arcs = [(0, 1), (1, 2), (2, 0), (0, 2)];
        for graph in 0..81usize {
            let kinds: [usize; 4] =
                std::array::from_fn(|index| graph / 3usize.pow(index as u32) % 3);
            for mask in 0..64usize {
                let flags = |shift| {
                    IdTable::from_rows(
                        ids.into_iter()
                            .enumerate()
                            .map(|(index, id)| (id, mask & (1usize << (shift + index)) != 0)),
                    )
                    .unwrap()
                };
                let binders = flags(0usize);
                let authored = flags(3usize);
                let mut expected = [false; 3];
                loop {
                    let before = expected;
                    for ((caller, callee), kind) in arcs.into_iter().zip(kinds) {
                        if kind != 0 && binders.get(ids[caller]) == Some(&true) {
                            expected[caller] |= before[callee]
                                || (kind == 2 && authored.get(ids[callee]) == Some(&false));
                        }
                    }
                    if before == expected {
                        break;
                    }
                }
                let result = compute_callback_downgrades(&binders, &authored, |id| {
                    arcs.into_iter()
                        .zip(kinds)
                        .filter_map(move |((caller, callee), kind)| {
                            (id == ids[caller] && kind != 0).then_some(CallbackDependency {
                                callee: ids[callee],
                                is_static_binding: kind == 2,
                            })
                        })
                });
                assert_eq!(
                    result.values().as_slice(),
                    expected,
                    "graph {graph}, mask {mask}"
                );
            }
        }
    }

    #[test]
    fn outer_wrapper_reaching_unranked_cycle_is_marked_while_ranked_or_acyclic_are_not() {
        let m1 = machine(1); // outer wrapper -> calls unranked cycle m2
        let m2 = machine(2); // unranked cycle: m2 -> m3 -> m2
        let m3 = machine(3);
        let m4 = machine(4); // outer wrapper -> calls ranked cycle m5
        let m5 = machine(5); // ranked self-cycle
        let m6 = machine(6); // acyclic unranked wrapper -> m7
        let m7 = machine(7); // acyclic leaf

        let unranked = IdTable::from_rows([
            (m1, true),
            (m2, true),
            (m3, true),
            (m4, true),
            (m5, false),
            (m6, true),
            (m7, true),
        ])
        .unwrap();
        let edges = IdTable::from_rows([
            (m1, vec![m2]),
            (m2, vec![m3]),
            (m3, vec![m2]),
            (m4, vec![m5]),
            (m5, vec![m5]),
            (m6, vec![m7]),
            (m7, vec![]),
        ])
        .unwrap();
        let reaches =
            compute_reaches_unranked_cycle(&unranked, |id| edges.get(id).unwrap().iter().copied());

        assert_eq!(reaches.get(m1), Some(&true));
        assert_eq!(reaches.get(m2), Some(&true));
        assert_eq!(reaches.get(m3), Some(&true));
        assert_eq!(reaches.get(m4), Some(&false));
        assert_eq!(reaches.get(m5), Some(&false));
        assert_eq!(reaches.get(m6), Some(&false));
        assert_eq!(reaches.get(m7), Some(&false));
    }

    #[test]
    fn cycle_reach_matches_transitive_closure_on_three_machines() {
        let machines = [1, 2, 3].map(machine);
        for graph in 0..512u16 {
            // Include self calls, but do not add reflexive edges. A nonempty
            // path from a node to itself is exactly a cycle.
            let edges: [[bool; 3]; 3] = std::array::from_fn(|caller| {
                std::array::from_fn(|callee| graph & (1 << (3 * caller + callee)) != 0)
            });
            let mut paths = edges;
            for via in 0..3 {
                for caller in 0..3 {
                    for callee in 0..3 {
                        paths[caller][callee] |= paths[caller][via] && paths[via][callee];
                    }
                }
            }
            for mask in 0..8u8 {
                let unranked = IdTable::from_rows(
                    machines
                        .into_iter()
                        .enumerate()
                        .map(|(index, id)| (id, mask & (1 << index) != 0)),
                )
                .unwrap();
                let reaches = compute_reaches_unranked_cycle(&unranked, |id| {
                    let row = edges[id.get() as usize - 1];
                    machines
                        .into_iter()
                        .zip(row)
                        .filter_map(|(callee, present)| present.then_some(callee))
                });
                let expected = paths.map(|row| {
                    (0..3).any(|target| {
                        row[target] && paths[target][target] && mask & (1 << target) != 0
                    })
                });
                assert_eq!(
                    reaches.values().as_slice(),
                    expected,
                    "graph {graph}, mask {mask}"
                );
            }
        }
    }

    #[test]
    fn cycle_reach_uses_table_ordinals_and_settled_callees() {
        // A ranked pair reaches an unranked self-loop twice. Another
        // ranked pair is isolated and must stay clear.
        let [leaf, caller, partner, isolated, peer] = [41, 42, 43, 44, 45].map(machine);
        let unranked = IdTable::from_rows([
            (leaf, true),
            (caller, false),
            (partner, false),
            (isolated, false),
            (peer, false),
        ])
        .unwrap();
        let edges: [&[MachineId]; 5] = [
            &[leaf],
            &[partner],
            &[caller, leaf, leaf],
            &[peer],
            &[isolated, machine(40), machine(46)],
        ];
        let reaches = compute_reaches_unranked_cycle(&unranked, |id| {
            edges[(id.get() - leaf.get()) as usize].iter().copied()
        });
        assert_eq!(reaches.get(leaf), Some(&true));
        assert_eq!(
            reaches.values().as_slice(),
            [true, true, true, false, false]
        );
    }
}
