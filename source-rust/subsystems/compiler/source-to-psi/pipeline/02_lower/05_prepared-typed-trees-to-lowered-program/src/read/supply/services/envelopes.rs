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
                    .collect()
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
        let mut downgraded = self.symbols.map(|_, _| false);
        if any_binder {
            loop {
                let mut changed = false;
                for (id, uses) in calls.iter() {
                    if downgraded.get(id) == Some(&true) {
                        continue;
                    }
                    if has_binder_instance.get(id) != Some(&true) {
                        continue;
                    }
                    let mut silent_binder = false;
                    for invocation in &uses.sites {
                        let CallTarget::Machine(callee) = invocation.target else {
                            continue;
                        };
                        if invocation.static_binding.is_some() {
                            if authored_terminates.get(*callee) != Some(&true)
                                || downgraded.get(*callee) == Some(&true)
                            {
                                silent_binder = true;
                                break;
                            }
                        } else if !invocation.forwarded_binders.is_empty()
                            && downgraded.get(*callee) == Some(&true)
                        {
                            silent_binder = true;
                            break;
                        }
                    }
                    if silent_binder {
                        *downgraded.get_mut(id).expect("downgraded termination row") = true;
                        changed = true;
                    }
                }
                if !changed {
                    break;
                }
            }
        }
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
        if any_binder_depends {
            loop {
                let mut grew = false;
                for (id, uses) in calls.iter() {
                    for call in &uses.sites {
                        if call.forwarded_binders.is_empty() {
                            continue;
                        }
                        let CallTarget::Machine(callee) = call.target else {
                            continue;
                        };
                        if binder_depends
                            .get(*callee)
                            .is_none_or(|depends| depends.iter().all(Vec::is_empty))
                        {
                            continue;
                        }
                        let callee_depends = binder_depends
                            .get(*callee)
                            .expect("callee depends checked above")
                            .clone();
                        for &(callee_pos, caller_pos) in call.forwarded_binders {
                            for (axis, callee_axis) in callee_depends.iter().enumerate() {
                                if callee_axis.contains(&callee_pos) && allows(id, caller_pos, axis)
                                {
                                    let row =
                                        &mut binder_depends.get_mut(id).expect("machine row")[axis];
                                    if !row.contains(&caller_pos) {
                                        row.push(caller_pos);
                                        grew = true;
                                    }
                                }
                            }
                        }
                    }
                }
                if !grew {
                    break;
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
        loop {
            let mut changed = false;
            for (id, uses) in calls.iter() {
                let mut reached = empty();
                let mut reached_known = KnownAxes::ALL;
                reached.service_reach.clone_from(&uses.services);
                for invocation in &uses.sites {
                    if let Some(required) = invocation.required_contract {
                        reached_known.intersect(self.declaration_axes(
                            id,
                            required,
                            &declaration_policies,
                            &known,
                        )?);
                    } else if let CallTarget::Machine(callee) = invocation.target {
                        reached_known.intersect(*known.get(*callee).ok_or_else(|| {
                            foreign(id, "callee lost its operational inference state")
                        })?);
                    }
                    let target_signature = self.source_call_signature(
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
                            &self.declarations,
                            required,
                            id,
                            Construct::Machine,
                        )?;
                        &declaration.envelope
                    } else {
                        match invocation.target {
                            CallTarget::Machine(callee) => terminal_check_tables::row(
                                &published,
                                *callee,
                                id,
                                Construct::Machine,
                            )?,
                            CallTarget::Selected { contract, .. } => {
                                &self
                                    .callables
                                    .contracts
                                    .get(*contract)
                                    .ok_or_else(|| {
                                        foreign(
                                            id,
                                            "invocation lost its retained callable contract",
                                        )
                                    })?
                                    .envelope
                            }
                            CallTarget::Boundary { boundary, .. } => {
                                &self
                                    .boundaries
                                    .row(*boundary)
                                    .ok_or_else(|| {
                                        foreign(
                                            id,
                                            "invocation lost its retained boundary contract",
                                        )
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
                                let contract = callable_at(&self.records, actual.result, suffix)
                                    .ok_or_else(|| {
                                        foreign(
                                            id,
                                            "invocation permission selects no callable in its actual",
                                        )
                                    })?;
                                let actual =
                                    self.callables.contracts.get(contract).ok_or_else(|| {
                                        foreign(
                                            id,
                                            "invoked actual has no retained callable contract",
                                        )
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
                let previous_known = known
                    .get_mut(id)
                    .ok_or_else(|| foreign(id, "callable lost its operational inference state"))?;
                if *previous_known != next_known {
                    *previous_known = next_known;
                    changed = true;
                }
                let next = policy.complete(reached);
                let previous = published
                    .get_mut(id)
                    .ok_or_else(|| foreign(id, "callable has no envelope row"))?;
                if *previous != next {
                    *previous = next;
                    changed = true;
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
                let reached = published
                    .get(selection.body)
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
                    changed = true;
                }
            }
            if !changed {
                break;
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
            !self.requirements.contains(&id)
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
                || (self.requirements.contains(callee)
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

/// Return whether each machine can reach any unranked machine that lies on a
/// call cycle. A callback-instantiated wrapper that enters an unranked loop
/// helper must not be promoted to `terminates` via `callback_only_opt_out`.
fn compute_reaches_unranked_cycle(
    unranked: &IdTable<MachineId, bool>,
    direct_callees: impl Fn(MachineId) -> Vec<MachineId>,
) -> IdTable<MachineId, bool> {
    let n = unranked.len();
    if n == 0 || !unranked.values().any(|&flag| flag) {
        return unranked.map(|_, _| false);
    }
    let mut adj_offsets: Vec<usize> = Vec::with_capacity(n + 1);
    let mut adj_targets: Vec<usize> = Vec::new();
    let mut is_unranked: Vec<bool> = Vec::with_capacity(n);
    let mut has_self_loop: Vec<bool> = vec![false; n];
    adj_offsets.push(0);
    for (id, &flag) in unranked.iter() {
        let u = (id.get() - 1) as usize;
        is_unranked.push(flag);
        let start = adj_targets.len();
        for callee in direct_callees(id) {
            if unranked.get(callee).is_some() {
                let v = (callee.get() - 1) as usize;
                if v == u {
                    has_self_loop[u] = true;
                } else {
                    adj_targets.push(v);
                }
            }
        }
        if adj_targets.len() - start > 1 {
            adj_targets[start..].sort_unstable();
            let mut write = start + 1;
            for read in (start + 1)..adj_targets.len() {
                if adj_targets[read] != adj_targets[write - 1] {
                    adj_targets[write] = adj_targets[read];
                    write += 1;
                }
            }
            adj_targets.truncate(write);
        }
        adj_offsets.push(adj_targets.len());
    }

    // Iterative Tarjan SCC in O(V + E). Tarjan pops SCCs in reverse topological
    // order, so every outgoing edge from an SCC points to an already-settled SCC.
    let mut index = vec![u32::MAX; n];
    let mut lowlink = vec![0u32; n];
    let mut on_stack = vec![false; n];
    let mut tarjan_stack: Vec<usize> = Vec::with_capacity(n);
    let mut scc_id = vec![u32::MAX; n];
    let mut scc_reaches: Vec<bool> = Vec::with_capacity(n);
    let mut next_index: u32 = 0;
    let mut dfs_stack: Vec<(usize, usize)> = Vec::new();

    for start in 0..n {
        if index[start] != u32::MAX {
            continue;
        }
        index[start] = next_index;
        lowlink[start] = next_index;
        next_index += 1;
        tarjan_stack.push(start);
        on_stack[start] = true;
        dfs_stack.push((start, adj_offsets[start]));

        while let Some((u, edge_pos)) = dfs_stack.last_mut() {
            let u = *u;
            if *edge_pos < adj_offsets[u + 1] {
                let v = adj_targets[*edge_pos];
                *edge_pos += 1;
                if index[v] == u32::MAX {
                    index[v] = next_index;
                    lowlink[v] = next_index;
                    next_index += 1;
                    tarjan_stack.push(v);
                    on_stack[v] = true;
                    dfs_stack.push((v, adj_offsets[v]));
                } else if on_stack[v] {
                    lowlink[u] = lowlink[u].min(index[v]);
                }
            } else {
                dfs_stack.pop();
                if let Some(&(parent, _)) = dfs_stack.last() {
                    lowlink[parent] = lowlink[parent].min(lowlink[u]);
                }
                if lowlink[u] == index[u] {
                    let c = scc_reaches.len() as u32;
                    let mut member_start = tarjan_stack.len();
                    loop {
                        member_start -= 1;
                        let w = tarjan_stack[member_start];
                        on_stack[w] = false;
                        scc_id[w] = c;
                        if w == u {
                            break;
                        }
                    }
                    let members = &tarjan_stack[member_start..];
                    let multi = members.len() > 1;
                    let mut reaches = false;
                    for &member in members {
                        if is_unranked[member] && (multi || has_self_loop[member]) {
                            reaches = true;
                            break;
                        }
                        for &v in &adj_targets[adj_offsets[member]..adj_offsets[member + 1]] {
                            let target_scc = scc_id[v];
                            if target_scc != c && scc_reaches[target_scc as usize] {
                                reaches = true;
                                break;
                            }
                        }
                        if reaches {
                            break;
                        }
                    }
                    tarjan_stack.truncate(member_start);
                    scc_reaches.push(reaches);
                }
            }
        }
    }

    unranked.map(|id, _| scc_reaches[scc_id[(id.get() - 1) as usize] as usize])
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
        let reaches = compute_reaches_unranked_cycle(&unranked, |id| {
            edges.get(id).cloned().unwrap_or_default()
        });

        assert_eq!(reaches.get(m1), Some(&true));
        assert_eq!(reaches.get(m2), Some(&true));
        assert_eq!(reaches.get(m3), Some(&true));
        assert_eq!(reaches.get(m4), Some(&false));
        assert_eq!(reaches.get(m5), Some(&false));
        assert_eq!(reaches.get(m6), Some(&false));
        assert_eq!(reaches.get(m7), Some(&false));
    }
}
