//! Keep each callable's authored permissions separate from what its body reaches.
//! Private omitted axes are inferred from actual calls, never from callers or a
//! list of eligible implementations. Published axes are checked as ceilings.
use crate::callables::static_contracts::SourceImplementation;
use crate::read::refuse_at;
pub(crate) use crate::read::unavailable;

use crate::publication::reach::{SourceEnvelope, SourceInvocation as Invocation};
use crate::source_state::TypedTrees;
use crate::source_state::signature::{
    AuthoredInvocation, AuthoredInvocationTarget, StateSignature,
};
use arena::IdTable;
use semantic_vocabulary::ServiceReachId;
use semantic_vocabulary::ServiceReachRowId;
use semantic_vocabulary::{ContractId, MachineId};
use source_declarations::TerminationGuarantee;
use source_declarations::TerminationInterface;
use terminal_check_tables::{Checked, Construct};
use terminal_psi::{TerminalCallableTermination, TerminalModule};

use crate::body::{
    Body, CallTarget, Expression, ExpressionKind as E, RecordType, Signature, Statement,
    StorageShape, Target, ValueType,
};
use crate::read::Program;

pub(in crate::read) fn service(
    typed: &TypedTrees,
    context: MachineId,
    id: ServiceReachId,
) -> Checked<ServiceReachId> {
    typed
        .service_reaches
        .definition(id)
        .ok_or_else(|| unavailable(context, "service permission names an absent declaration"))?;
    Ok(typed.service_reaches.canonical_id(id))
}

pub(in crate::read) fn service_closure(
    typed: &TypedTrees,
    context: MachineId,
    roots: &[ServiceReachId],
) -> Checked<Vec<ServiceReachId>> {
    crate::publication::reach::source_closure(typed, context, roots)
}

pub(crate) fn finite_reach(
    typed: &TypedTrees,
    context: MachineId,
    mut row: ServiceReachRowId,
) -> Checked<Vec<ServiceReachId>> {
    let mut active = Vec::new();
    loop {
        if row.0 == 0 || row.0 as usize > typed.service_reach_rows.len() || active.contains(&row) {
            return Err(unavailable(
                context,
                "callable has an open, stale or cyclic service ceiling",
            ));
        }
        active.push(row);
        match typed.service_reach_rows.abstract_bound(row) {
            Some(bound) => row = bound,
            None => return service_closure(typed, context, typed.service_reach_rows.services(row)),
        }
    }
}

pub(in crate::read) fn invocations(
    typed: &TypedTrees,
    context: MachineId,
    authored: arena::RootRows<'_, AuthoredInvocation>,
    parameters: arena::RootRows<'_, crate::source_state::signature::StateParameter>,
) -> Checked<Vec<Invocation>> {
    let mut targets = Vec::new();
    for invocation in authored {
        let target = match invocation.target {
            AuthoredInvocationTarget::Parameter { ordinal, symbol }
                if symbol.is_valid()
                    && parameters
                        .get(ordinal as usize)
                        .is_some_and(|parameter| parameter.symbol == symbol) =>
            {
                let source = ordinal as usize;
                if parameters[source].relevance != language_core::BindingRelevance::Relevant {
                    return Err(unavailable(
                        context,
                        "invocation permission names an erased formal",
                    ));
                }
                let runtime = parameters
                    .slice(0..source)
                    .iter()
                    .filter(|formal| formal.relevance == language_core::BindingRelevance::Relevant)
                    .count();
                Invocation::Parameter(u32::try_from(runtime).map_err(|_| {
                    unavailable(context, "invocation runtime parameter coordinate overflow")
                })?)
            }
            AuthoredInvocationTarget::AppliedService(id) => {
                Invocation::Service(service(typed, context, id)?)
            }
            AuthoredInvocationTarget::Service(symbol) if symbol.is_valid() => {
                let id = typed.service_reaches.id_for_symbol(symbol).ok_or_else(|| {
                    unavailable(
                        context,
                        "invocation permission has no exact service declaration",
                    )
                })?;
                Invocation::Service(service(typed, context, id)?)
            }
            _ => {
                return Err(unavailable(
                    context,
                    "invocation permission has an unresolved target",
                ));
            }
        };
        targets.push(target);
    }
    targets.sort();
    targets.dedup();
    Ok(targets)
}

pub(in crate::read) fn termination(
    context: MachineId,
    guarantee: &TerminationGuarantee,
) -> Checked<TerminalCallableTermination> {
    match guarantee {
        TerminationGuarantee::NoGuarantee => Ok(TerminalCallableTermination::NotGuaranteed),
        TerminationGuarantee::Terminates { premises } if premises.is_empty() => {
            Ok(TerminalCallableTermination::Terminates {
                premises: Vec::new(),
            })
        }
        TerminationGuarantee::Terminates { .. } => Err(unavailable(
            context,
            "callable termination premises need retained lowered progress subjects",
        )),
    }
}

/// Extract per-cause crash permissions (`[Trap, Abort]`) and termination promise
/// from a static callback requirement signature.
/// - `crashes none` -> `[false, false]`
/// - explicit `crashes Cause` clause(s) -> `[has_trap, has_abort]`
/// - omitted `crashes` (deferred) -> `[true, true]`
pub(crate) fn static_callback_boolean_bounds(
    typed: &TypedTrees,
    signature: &StateSignature,
) -> ([bool; 2], bool) {
    let mut authored_trap = false;
    let mut authored_abort = false;
    let mut has_crash_clause = false;
    for contract in typed.signature_contracts.span_or_empty(signature.contracts) {
        if let crate::source_state::signature::SignatureContractKind::Crashes { cause, .. } =
            &contract.kind
        {
            has_crash_clause = true;
            match cause {
                crate::source_state::signature::CrashCause::Trap => authored_trap = true,
                crate::source_state::signature::CrashCause::Abort => authored_abort = true,
            }
        }
    }
    let crashes = if signature.declares_no_crash_route {
        [false, false]
    } else if has_crash_clause {
        [authored_trap, authored_abort]
    } else {
        [true, true]
    };
    let terminates = matches!(
        signature.termination_guarantee,
        TerminationGuarantee::Terminates { .. }
    );
    (crashes, terminates)
}

/// Whether `symbol` or an enclosing machine whose nested state it is authored `terminates`.
pub(crate) fn enclosing_authored_terminates(
    typed: &TypedTrees,
    mut symbol: symbols::SymbolHandle,
) -> bool {
    loop {
        if typed.machine_by_symbol(symbol).is_some_and(|machine| {
            matches!(
                machine.termination_plan.interface,
                TerminationInterface::Published(TerminationGuarantee::Terminates { .. })
            )
        }) {
            return true;
        }
        let parent = typed.symbols.get(symbol).parent;
        if !parent.is_valid() || typed.symbols.get(parent).kind != symbols::SymbolKind::Machine {
            return false;
        }
        symbol = parent;
    }
}

fn nested_in_generic_machine(typed: &TypedTrees, symbol: symbols::SymbolHandle) -> bool {
    if typed.symbols.get(symbol).kind != symbols::SymbolKind::Machine {
        return false;
    }
    let mut current = typed.symbols.get(symbol).parent;
    while current.is_valid() && typed.symbols.get(current).kind == symbols::SymbolKind::Machine {
        if typed
            .machine_by_symbol(current)
            .is_some_and(|machine| !typed.machine_type_parameters(machine).is_empty())
        {
            return true;
        }
        current = typed.symbols.get(current).parent;
    }
    false
}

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
            .ok_or_else(|| unavailable(context, "callable invocation permission span is stale"))?;
        let parameters = self
            .typed
            .state_parameters
            .span(signature.parameters)
            .ok_or_else(|| unavailable(context, "callable parameter permission span is stale"))?;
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
        Some(crate::body::OperationalCeilings {
            suspension: policy.suspends,
            blocking: policy.blocks,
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
            direct
                || ((has_binder_instance.get(id) == Some(&true)
                    || nested_in_generic_machine(self.typed, *symbol))
                    && enclosing_authored_terminates(self.typed, *symbol))
        });
        let mut downgraded = self.symbols.map(|_, _| false);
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
                .ok_or_else(|| unavailable(id, "callable has no retained signature"))?;
            let body = terminal_check_tables::row(bodies, id, id, Construct::Machine)?;
            calls.push(CallCollector::for_body(id, signature, body, &self.records)?);
        }
        let (has_binder_instance, authored_terminates, downgraded) =
            self.callback_termination_downgrades(&calls);
        for (id, is_downgraded) in downgraded.iter() {
            if *is_downgraded && authored_terminates.get(id) == Some(&true) {
                self.signatures
                    .get_mut(id)
                    .ok_or_else(|| unavailable(id, "downgraded termination lost its signature"))?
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
                    .ok_or_else(|| unavailable(id, "nested termination lost its signature"))?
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
                .ok_or_else(|| unavailable(id, "callable has no retained signature"))?;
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
                    .ok_or_else(|| unavailable(id, "named invocation permission span is stale"))?;
                let states = self
                    .typed
                    .machine_states
                    .span(machine.states)
                    .ok_or_else(|| unavailable(id, "named callable has a stale state span"))?;
                let Some([state]) = states.as_array() else {
                    return Err(unavailable(
                        id,
                        "named callable needs one exact entry state",
                    ));
                };
                let parameters = self
                    .typed
                    .state_parameters
                    .span(state.parameters)
                    .ok_or_else(|| unavailable(id, "named callable has a stale parameter span"))?;
                let termination = match &machine.termination_plan.interface {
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
                        unavailable(id, "abstract callable has no retained operational contract")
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
                .ok_or_else(|| unavailable(id, "callable lost its source policy coordinate"))?;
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
        for (id, uses) in calls.iter() {
            for call in &uses.sites {
                if let Some(position) = call.static_binding {
                    for axis in 0..4 {
                        if allows(id, position, axis) {
                            let row = &mut binder_depends.get_mut(id).expect("machine row")[axis];
                            if !row.contains(&position) {
                                row.push(position);
                            }
                        }
                    }
                }
            }
        }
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
                    let Some(callee_depends) = binder_depends.get(*callee).cloned() else {
                        continue;
                    };
                    for &(callee_pos, caller_pos) in call.forwarded_binders {
                        for (axis, callee_axis) in callee_depends.iter().enumerate() {
                            if callee_axis.contains(&callee_pos) && allows(id, caller_pos, axis) {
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
        self.binder_crash_relaxations =
            binder_depends.map(|_, depends| [!depends[2].is_empty(), !depends[3].is_empty()]);
        for (id, depends) in binder_depends.iter() {
            if depends[0].is_empty() && depends[1].is_empty() {
                continue;
            }
            let policy = policies
                .get_mut(id)
                .ok_or_else(|| unavailable(id, "callable has no header policy"))?;
            if !depends[0].is_empty() && policy.suspends == Some(true) {
                policy.suspends = None;
            }
            if !depends[1].is_empty() && policy.blocks == Some(true) {
                policy.blocks = None;
            }
            let row = published
                .get_mut(id)
                .ok_or_else(|| unavailable(id, "callable has no envelope row"))?;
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
                            unavailable(id, "callee lost its operational inference state")
                        })?);
                    }
                    let target_signature = self.source_call_signature(
                        id,
                        invocation.target,
                        invocation.required_contract,
                    )?;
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
                                        unavailable(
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
                                        unavailable(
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
                                        unavailable(
                                            id,
                                            "invocation permission names no runtime formal",
                                        )
                                    })?;
                                let actual =
                                    invocation.arguments.get(source_position).ok_or_else(|| {
                                        unavailable(
                                            id,
                                            "invocation permission lost its exact actual",
                                        )
                                    })?;
                                // An actual that joins several callable
                                // formals hands the callee each of them.
                                let forwarded: Vec<_> = invocation
                                    .parameter_arguments
                                    .iter()
                                    .filter(|(argument, _)| *argument == source_position)
                                    .map(|(_, parameter)| {
                                        let borrowed = target_signature.borrowed.iter()
                                            .any(|formal| formal.position == source_position);
                                        parameter.invocation(suffix, borrowed).ok_or_else(|| {
                                            unavailable(id, "the invocation path does not reach the borrowed callable")
                                        })
                                    })
                                    .collect::<Checked<_>>()?;
                                if !forwarded.is_empty() {
                                    union(&mut reached.invocations, &forwarded);
                                    continue;
                                }
                                let contract = callable_at(&self.records, actual.result, suffix)
                                    .ok_or_else(|| unavailable(
                                        id,
                                        "invocation permission selects no callable in its actual",
                                    ))?;
                                let actual =
                                    self.callables.contracts.get(contract).ok_or_else(|| {
                                        unavailable(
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
                    for parameter in &invocation.selected_parameters {
                        let selection = parameter.invocation(&[], false).ok_or_else(|| {
                            unavailable(id, "the selected reference has no callable value")
                        })?;
                        union(&mut reached.invocations, &[selection]);
                    }
                }
                let policy = policies
                    .get(id)
                    .ok_or_else(|| unavailable(id, "callable has no header policy"))?;
                let next_known = if abstract_requirements.binary_search(&id).is_ok() {
                    KnownAxes::of_policy(policy)
                } else {
                    reached_known.with_policy(policy)
                };
                let previous_known = known.get_mut(id).ok_or_else(|| {
                    unavailable(id, "callable lost its operational inference state")
                })?;
                if *previous_known != next_known {
                    *previous_known = next_known;
                    changed = true;
                }
                let next = policy.complete(reached);
                let previous = published
                    .get_mut(id)
                    .ok_or_else(|| unavailable(id, "callable has no envelope row"))?;
                if *previous != next {
                    *previous = next;
                    changed = true;
                }
            }
            for (contract, policy) in declaration_policies.iter() {
                let declaration = self.declarations.get_mut(contract).ok_or_else(|| {
                    unavailable(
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
                        unavailable(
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
                    .ok_or_else(|| unavailable(id, "downgraded termination subject has no row"))?
                    .termination = TerminalCallableTermination::NotGuaranteed;
                self.signatures
                    .get_mut(id)
                    .ok_or_else(|| unavailable(id, "downgraded termination lost its signature"))?
                    .termination = crate::body::Termination::Silent;
            } else if !*downgraded
                && authored_terminates.get(id) == Some(&true)
                && (has_binder_instance.get(id) == Some(&true)
                    || self
                        .symbols
                        .get(id)
                        .is_some_and(|symbol| nested_in_generic_machine(self.typed, *symbol)))
            {
                published
                    .get_mut(id)
                    .ok_or_else(|| unavailable(id, "nested termination subject has no row"))?
                    .termination = TerminalCallableTermination::Terminates {
                    premises: Vec::new(),
                };
                self.signatures
                    .get_mut(id)
                    .ok_or_else(|| unavailable(id, "nested termination lost its signature"))?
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
                    .ok_or_else(|| unavailable(id, "progress subject has no invocation row"))?;
                if local_termination.get(id) != Some(&true)
                    || !uses.sites.iter().all(|invocation| {
                        call_terminates(self, invocation, &local_termination)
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
                            .ok_or_else(|| unavailable(id, "termination subject has no row"))? =
                            false;
                    }
                }
            }
        }
        for (id, eligible) in private.iter() {
            if *eligible && local_termination.get(id) == Some(&true) {
                published
                    .get_mut(id)
                    .ok_or_else(|| unavailable(id, "private progress subject has no envelope"))?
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
            ) && calls
                .get(id)
                .ok_or_else(|| unavailable(id, "termination subject has no invocations"))?
                .sites
                .iter()
                .any(|invocation| {
                    !call_terminates(self, invocation, &local_termination)
                        && !is_binder_termination_premise(id, invocation)
                })
            {
                return Err(unavailable(
                    id,
                    "termination promise invokes a callable without a termination guarantee",
                ));
            }
            let complete = *known
                .get(id)
                .ok_or_else(|| unavailable(id, "callable lost its operational inference state"))?;
            // An inferred boolean is useful even when an unrelated reach axis
            // remains open. Never turn that partial result into a full envelope.
            let signature = self
                .signatures
                .get_mut(id)
                .ok_or_else(|| unavailable(id, "callable lost its retained signature"))?;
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
                .map_err(|reason| unavailable(id, reason))?;
        }
        self.checking_envelopes = checking_envelopes;
        Ok(())
    }

    fn declaration_axes(
        &self,
        caller: MachineId,
        contract: ContractId,
        policies: &IdTable<ContractId, Policy>,
        known: &IdTable<MachineId, KnownAxes>,
    ) -> Checked<KnownAxes> {
        let policy = policies.get(contract).ok_or_else(|| {
            unavailable(caller, "selected public contract lost its declared policy")
        })?;
        match self.declarations.get(contract).map(|row| &row.selection) {
            Some(Some(selection)) => known
                .get(selection.body)
                .map(|axes| axes.with_policy(policy))
                .ok_or_else(|| {
                    unavailable(
                        caller,
                        "selected public contract lost its implementation bounds",
                    )
                }),
            Some(None) => Ok(KnownAxes::of_policy(policy)),
            None => Err(unavailable(
                caller,
                "public contract lost its selection coordinate",
            )),
        }
    }

    fn declaration_policies(&self) -> Checked<IdTable<ContractId, Policy>> {
        let diagnostic = MachineId::new(1).expect("nonzero diagnostic identity");
        let mut policies = IdTable::default();
        for (contract, declaration) in self.declarations.iter() {
            let signature = &declaration.signature;
            let envelope = &declaration.envelope;
            let policy = Policy {
                reach: (declaration.selection.is_none()
                    && matches!(signature.reaches, crate::Ceiling::Authored(_)))
                .then(|| envelope.service_reach.clone()),
                invokes: matches!(signature.invokes, crate::Ceiling::Authored(_))
                    .then(|| envelope.invocations.clone()),
                suspends: signature.operational.suspension,
                blocks: signature.operational.blocking,
                termination: envelope.termination.clone(),
            };
            if declaration.selection.is_none()
                && (policy.reach.is_none()
                    || policy.invokes.is_none()
                    || policy.suspends.is_none()
                    || policy.blocks.is_none())
            {
                return Err(unavailable(
                    diagnostic,
                    "unselected public contract retains an open operational axis",
                ));
            }
            if policies.push(policy) != contract {
                return Err(unavailable(
                    diagnostic,
                    "public contract policy lost its exact coordinate",
                ));
            }
        }
        Ok(policies)
    }

    pub(in crate::read) fn retain_requirement_policy(
        &mut self,
        id: MachineId,
        signature: &StateSignature,
        source_owner: symbols::SymbolHandle,
    ) -> Checked<()> {
        let parameters = self
            .typed
            .state_parameters
            .span(signature.parameters)
            .ok_or_else(|| unavailable(id, "requirement policy has a stale parameter span"))?;
        let authored = self
            .typed
            .signature_invokes
            .span(signature.invokes)
            .ok_or_else(|| unavailable(id, "requirement policy has a stale invocation span"))?;
        // A requirement's written reach is a ceiling on admitted
        // implementations (`effects.md`, `conformances.md`). A concrete
        // member keeps its own authored ceiling or inferred body reach,
        // while the requirement itself keeps its declared bound.
        let reach = if source_owner != signature.symbol {
            crate::publication::reach::written_ceiling(self.typed, id, source_owner)?
        } else {
            crate::publication::reach::authored_source_ceiling(
                self.typed,
                id,
                signature.symbol,
                signature.service_reach_row,
            )?
        };
        let policy = Policy {
            reach,
            invokes: Some(invocations(self.typed, id, authored, parameters)?),
            suspends: Some(signature.suspends),
            blocks: Some(signature.blocks),
            termination: termination(id, &signature.termination_guarantee)?,
        };
        while self.declared_envelope_policies.len() < id.get() as usize {
            self.declared_envelope_policies.push(None);
        }
        let saved = self
            .declared_envelope_policies
            .get_mut(id)
            .ok_or_else(|| unavailable(id, "requirement policy has no exact callable row"))?;
        if saved.is_some() {
            return Err(unavailable(id, "requirement policy was already retained"));
        }
        *saved = Some(policy);
        Ok(())
    }

    pub(in crate::read) fn retain_pure_requirement_policy(&mut self, id: MachineId) -> Checked<()> {
        let policy = Policy {
            reach: Some(Vec::new()),
            invokes: Some(Vec::new()),
            suspends: Some(false),
            blocks: Some(false),
            termination: TerminalCallableTermination::Terminates {
                premises: Vec::new(),
            },
        };
        while self.declared_envelope_policies.len() < id.get() as usize {
            self.declared_envelope_policies.push(None);
        }
        let saved = self
            .declared_envelope_policies
            .get_mut(id)
            .ok_or_else(|| unavailable(id, "requirement policy has no exact callable row"))?;
        if saved.is_some() {
            return Err(unavailable(id, "requirement policy was already retained"));
        }
        *saved = Some(policy);
        Ok(())
    }

    pub(crate) fn retain_requirement_schema(&mut self, id: MachineId) -> Checked<()> {
        use crate::callables::static_contracts::{
            SourceSchema, SourceSchemaRequirement, SourceServiceCeiling, StaticSourceEnvelope,
        };
        if !self.requirements.contains(&id) {
            return Err(unavailable(
                id,
                "an abstract schema names no actual requirement",
            ));
        }
        let policy = self
            .declared_envelope_policies
            .get(id)
            .and_then(Option::as_ref)
            .ok_or_else(|| unavailable(id, "abstract requirement lost its source policy"))?;
        let signature = self.machine_signature(id)?;
        let declaration = self.machine_symbol(id)?;
        let abstract_types = signature
            .parameters
            .iter()
            .copied()
            .chain(signature.result)
            .filter_map(|value| match value {
                crate::body::ValueType::Rigid(rigid) => Some(rigid.0),
                _ => None,
            })
            .max()
            .map_or(Some(0), |last| last.checked_add(1))
            .ok_or_else(|| unavailable(id, "abstract requirement type namespace overflow"))?;
        let nominal_requirement = match self.typed.retained_static_machine_contract(declaration) {
            Some(crate::source_state::data::MachineParameterContractView::Nominal {
                requirement,
                ..
            }) => Some(requirement.symbol),
            _ => None,
        };
        let source = SourceSchemaRequirement {
            instance: Some((id, nominal_requirement)),
            declaration,
            abstract_types,
            signature: Some(signature.clone()),
            envelope: StaticSourceEnvelope {
                service_reach: match &policy.reach {
                    Some(row) => SourceServiceCeiling::Closed(row.clone()),
                    None => SourceServiceCeiling::Open,
                },
                invocations: policy.invokes.clone().ok_or_else(|| {
                    unavailable(id, "abstract requirement lost its invocation bound")
                })?,
                suspends: policy.suspends.ok_or_else(|| {
                    unavailable(id, "abstract requirement lost its suspension bound")
                })?,
                blocks: policy.blocks.ok_or_else(|| {
                    unavailable(id, "abstract requirement lost its blocking bound")
                })?,
                termination: policy.termination.clone(),
            },
        };
        let key = |symbol: symbols::SymbolHandle| (symbol.arena_index(), symbol.generation());
        match self
            .static_contracts
            .schemas
            .binary_search_by_key(&key(declaration), |schema| key(schema.declaration))
        {
            Ok(position) => {
                let schema = &mut self.static_contracts.schemas[position];
                if schema
                    .requirements
                    .last()
                    .is_some_and(|row| row.instance.is_some_and(|(earlier, _)| earlier >= id))
                {
                    return Err(unavailable(
                        id,
                        "abstract requirement schema was already retained",
                    ));
                }
                schema.requirements.push(source);
            }
            Err(position) => self.static_contracts.schemas.insert(
                position,
                SourceSchema {
                    declaration,
                    requirements: vec![source],
                    bindings: Vec::new(),
                },
            ),
        }
        Ok(())
    }
}

fn call_terminates(
    program: &Program<'_>,
    invocation: &Use<'_>,
    named: &IdTable<MachineId, bool>,
) -> bool {
    if let Some(required) = invocation.required_contract {
        return program.declarations.get(required).is_some_and(|contract| {
            matches!(
                contract.envelope.termination,
                TerminalCallableTermination::Terminates { .. }
            )
        });
    }
    match invocation.target {
        CallTarget::Machine(machine) => named.get(*machine) == Some(&true),
        CallTarget::Selected { contract, .. } => program
            .callables
            .contracts
            .get(*contract)
            .is_some_and(|row| {
                matches!(
                    row.envelope.termination,
                    TerminalCallableTermination::Terminates { .. }
                )
            }),
        CallTarget::Boundary { boundary, .. } => {
            program.boundaries.row(*boundary).is_some_and(|row| {
                matches!(
                    row.envelope.termination,
                    TerminalCallableTermination::Terminates { .. }
                )
            })
        }
    }
}

/// A false bit means the corresponding inferred value is still unknown.
/// Body cycles start known and lose knowledge only through an open dependency;
/// the numeric/set fixed point remains separate from this completeness check.
#[derive(Clone, Copy, PartialEq, Eq)]
struct KnownAxes {
    reach: bool,
    invokes: bool,
    suspends: bool,
    blocks: bool,
}

impl KnownAxes {
    const ALL: Self = Self {
        reach: true,
        invokes: true,
        suspends: true,
        blocks: true,
    };

    fn of_policy(policy: &Policy) -> Self {
        Self {
            reach: policy.reach.is_some(),
            invokes: policy.invokes.is_some(),
            suspends: policy.suspends.is_some(),
            blocks: policy.blocks.is_some(),
        }
    }

    fn intersect(&mut self, dependency: Self) {
        self.reach &= dependency.reach;
        self.invokes &= dependency.invokes;
        self.suspends &= dependency.suspends;
        self.blocks &= dependency.blocks;
    }

    fn with_policy(self, policy: &Policy) -> Self {
        let authored = Self::of_policy(policy);
        Self {
            reach: self.reach || authored.reach,
            invokes: self.invokes || authored.invokes,
            suspends: self.suspends || authored.suspends,
            blocks: self.blocks || authored.blocks,
        }
    }

    fn is_complete(self) -> bool {
        self == Self::ALL
    }
}

#[derive(Clone)]
pub(in crate::read) struct Policy {
    reach: Option<Vec<ServiceReachId>>,
    invokes: Option<Vec<Invocation>>,
    suspends: Option<bool>,
    blocks: Option<bool>,
    termination: TerminalCallableTermination,
}
impl Policy {
    fn initial(&self) -> SourceEnvelope {
        SourceEnvelope {
            service_reach: self.reach.clone().unwrap_or_default(),
            invocations: self.invokes.clone().unwrap_or_default(),
            suspends: self.suspends.unwrap_or(false),
            blocks: self.blocks.unwrap_or(false),
            termination: self.termination.clone(),
        }
    }
    fn complete(&self, reached: SourceEnvelope) -> SourceEnvelope {
        // Keep authored bounds even when a call exceeds them. The lowered-form
        // checker rejects that actual call at its source position on every axis.
        SourceEnvelope {
            service_reach: self.reach.clone().unwrap_or(reached.service_reach),
            invocations: self.invokes.clone().unwrap_or(reached.invocations),
            suspends: self.suspends.unwrap_or(reached.suspends),
            blocks: self.blocks.unwrap_or(reached.blocks),
            termination: self.termination.clone(),
        }
    }
}
fn empty() -> SourceEnvelope {
    SourceEnvelope {
        service_reach: Vec::new(),
        invocations: Vec::new(),
        suspends: false,
        blocks: false,
        termination: TerminalCallableTermination::NotGuaranteed,
    }
}
fn union_services(to: &mut Vec<ServiceReachId>, from: &[ServiceReachId]) {
    to.extend_from_slice(from);
    to.sort_by_key(|service| service.0);
    to.dedup();
}
fn union<T: Clone + Ord>(to: &mut Vec<T>, from: &[T]) {
    to.extend_from_slice(from);
    to.sort();
    to.dedup();
}
/// A local record can be supplied by any constructor of its type. Read the
/// contract at the invoked field even when its specific machine is unknown.
fn callable_at(
    records: &IdTable<semantic_vocabulary::StructuralTypeId, RecordType>,
    actual: Option<ValueType>,
    path: &[semantic_vocabulary::InvocationPathSegment],
) -> Option<semantic_vocabulary::CallableContractId> {
    use semantic_vocabulary::{InvocationPathSegment as Step, ScalarType};

    let mut ty = actual?;
    let mut path = path.iter();
    while let Some(step) = path.next() {
        let ValueType::Record(id, _, _) = ty else {
            return None;
        };
        let owner = records.get(id)?;
        ty = match step {
            Step::Field(name) => {
                owner
                    .fields()
                    .iter()
                    .find(|field| field.identity == *name)?
                    .value_type
            }
            Step::Case(name) => {
                let case = owner.cases().iter().find(|case| case.identity == *name)?;
                let Step::Field(name) = path.next()? else {
                    return None;
                };
                case.fields
                    .iter()
                    .find(|field| field.identity == *name)?
                    .value_type
            }
            Step::FixedIndex(index) => {
                let StorageShape::FixedArray {
                    element, length, ..
                } = owner.shape
                else {
                    return None;
                };
                if *index >= length.literal()? {
                    return None;
                }
                ValueType::record(element)
            }
            Step::Referent => {
                let StorageShape::Reference { referent, .. } = owner.shape else {
                    return None;
                };
                ValueType::record(referent)
            }
        };
    }
    let scalar = match ty {
        ValueType::Scalar(scalar, _) => scalar,
        ValueType::Record(id, _, _) => {
            let StorageShape::PrimitiveScalar { scalar_type, .. } = records.get(id)?.shape else {
                return None;
            };
            scalar_type
        }
        ValueType::Rigid(_) => return None,
    };
    match scalar {
        ScalarType::Callable(contract) => Some(contract),
        _ => None,
    }
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct FormalSelection {
    position: u32,
    path: Vec<semantic_vocabulary::InvocationPathSegment>,
    /// Reference carriers formed while selecting this caller place. A use
    /// of their referent denotes the selected place itself.
    borrows: usize,
}
impl FormalSelection {
    fn invocation(
        &self,
        suffix: &[semantic_vocabulary::InvocationPathSegment],
        borrowed_formal: bool,
    ) -> Option<Invocation> {
        use semantic_vocabulary::InvocationPathSegment as Step;
        // Passing a borrowed formal already lends its referent. An owned
        // reference actual retains each still-present layer in the callee.
        let pending = self.borrows.saturating_sub(usize::from(borrowed_formal));
        let (through, suffix) = suffix.split_at_checked(pending)?;
        if !through.iter().all(|step| *step == Step::Referent) {
            return None;
        }
        if self.path.is_empty() && suffix.is_empty() {
            return Some(Invocation::Parameter(self.position));
        }
        let mut path = Vec::with_capacity(self.path.len() + suffix.len());
        path.extend_from_slice(&self.path);
        path.extend_from_slice(suffix);
        Some(Invocation::ProjectedParameter {
            parameter: self.position,
            path,
        })
    }
}
struct Use<'a> {
    static_binding: Option<u32>,
    forwarded_binders: &'a [(u32, u32)],
    /// The caller's callable formals the invoked value may be.
    selected_parameters: Vec<FormalSelection>,
    parameter_arguments: Vec<(usize, FormalSelection)>,
    target: &'a CallTarget,
    required_contract: Option<ContractId>,
    arguments: &'a [Expression],
}

struct CallCollector<'a> {
    services: Vec<ServiceReachId>,
    sites: Vec<Use<'a>>,
    // Which caller parameters supplied the value now in each slot: one, or
    // each formal a `match` joined there. Empty when another value may be
    // there.
    parameters: Vec<Vec<FormalSelection>>,
    records: &'a IdTable<semantic_vocabulary::StructuralTypeId, RecordType>,
}

impl<'a> CallCollector<'a> {
    fn for_body(
        id: MachineId,
        signature: &Signature,
        body: &'a Body,
        records: &'a IdTable<semantic_vocabulary::StructuralTypeId, RecordType>,
    ) -> Checked<Self> {
        let mut collector = Self {
            services: Vec::new(),
            sites: Vec::new(),
            parameters: vec![Vec::new(); body.slots.len()],
            records,
        };
        for (slot, ty) in signature.parameters.iter().enumerate() {
            if matches!(
                ty,
                ValueType::Scalar(semantic_vocabulary::ScalarType::Callable(_), _)
                    | ValueType::Record(..)
            ) && let Some(position) = signature.runtime_parameter_position(slot)
                && let Some(binding) = collector.parameters.get_mut(slot)
            {
                binding.push(FormalSelection {
                    position: u32::try_from(position)
                        .map_err(|_| unavailable(id, "invocation parameter coordinate overflow"))?,
                    path: Vec::new(),
                    borrows: 0,
                });
            }
        }
        for statement in &body.statements {
            collect_statement(statement, &mut collector);
            // Evaluate the right-hand side against the old binding before replacing it.
            match statement {
                Statement::Observe { slot, value }
                | Statement::Bind { slot, value }
                | Statement::Store {
                    destination:
                        Expression {
                            kind: E::Slot(slot),
                            ..
                        },
                    value,
                    ..
                } => {
                    let parameter = collector.parameters(value);
                    *collector
                        .parameters
                        .get_mut(*slot)
                        .ok_or_else(|| unavailable(id, "binding names no body slot"))? = parameter;
                }
                _ => {}
            }
        }
        Ok(collector)
    }

    /// The caller's formals `expression` may be, or none when some value it
    /// may be came from elsewhere. A value `match` may be any of its arms,
    /// and a named machine is no formal: invoking it enters only what its
    /// callable type permits.
    fn parameters(&self, expression: &Expression) -> Vec<FormalSelection> {
        let mut found = Vec::new();
        if self.traced(expression, &mut found) {
            found.sort_unstable();
            found.dedup();
            found
        } else {
            Vec::new()
        }
    }

    fn traced(&self, expression: &Expression, found: &mut Vec<FormalSelection>) -> bool {
        use semantic_vocabulary::InvocationPathSegment as Step;
        match &expression.kind {
            E::Match { arms, default, .. } => {
                arms.iter().all(|(_, arm)| self.traced(arm, found))
                    && default
                        .as_deref()
                        .is_none_or(|default| self.traced(default, found))
            }
            E::Block {
                statements,
                value: Some(value),
            } if statements.is_empty() => self.traced(value, found),
            E::Field { base, field } | E::Payload { base, field, .. } => {
                let Some(ValueType::Record(record, _, _)) = base.result.as_ref() else {
                    return false;
                };
                let Some(record) = self.records.get(*record) else {
                    return false;
                };
                let cut = found.len();
                if !self.traced(base, found) {
                    return false;
                }
                let (case, fields) = match (&record.shape, &expression.kind) {
                    (StorageShape::Record(fields), E::Field { .. }) => (None, fields),
                    (StorageShape::Sum(cases), E::Payload { case, .. }) => {
                        let Some(case) = cases.get(*case) else {
                            return false;
                        };
                        (Some(case), &case.fields)
                    }
                    _ => return false,
                };
                let Some(field) = fields.get(*field) else {
                    return false;
                };
                for selection in &mut found[cut..] {
                    if selection.borrows != 0 {
                        return false;
                    }
                    if let Some(case) = case {
                        selection.path.push(Step::Case(case.identity.clone()));
                    }
                    selection.path.push(Step::Field(field.identity.clone()));
                }
                true
            }
            E::Referent(base) => {
                let cut = found.len();
                if !self.traced(base, found) {
                    return false;
                }
                for selection in &mut found[cut..] {
                    if selection.borrows != 0 {
                        selection.borrows -= 1;
                    } else {
                        selection.path.push(Step::Referent);
                    }
                }
                true
            }
            E::Index { base, index } => {
                let E::Integer(index) = &index.kind else {
                    return false;
                };
                let Ok(index) = (match index {
                    semantic_vocabulary::IntegerValue::Unsigned(value) => u64::try_from(*value),
                    semantic_vocabulary::IntegerValue::Signed(value) => u64::try_from(*value),
                }) else {
                    return false;
                };
                let cut = found.len();
                if !self.traced(base, found) {
                    return false;
                }
                for selection in &mut found[cut..] {
                    if selection.borrows != 0 {
                        return false;
                    }
                    selection.path.push(Step::FixedIndex(index));
                }
                true
            }
            E::Borrow { place, .. } => {
                let cut = found.len();
                if !self.traced(place, found) {
                    return false;
                }
                for selection in &mut found[cut..] {
                    selection.borrows += 1;
                }
                true
            }
            E::MachineValue { .. } => true,
            E::Requalify(value) => self.traced(value, found),
            _ => match Self::slot(expression).and_then(|slot| self.parameters.get(slot)) {
                Some(parameters) if !parameters.is_empty() => {
                    found.extend_from_slice(parameters);
                    true
                }
                _ => false,
            },
        }
    }

    fn slot(expression: &Expression) -> Option<usize> {
        match &expression.kind {
            E::Slot(slot) => Some(*slot),
            E::Requalify(value) => Self::slot(value),
            _ => None,
        }
    }
}

fn collect_statement<'a>(statement: &'a Statement, calls: &mut CallCollector<'a>) {
    match statement {
        Statement::RegisterAccess {
            inputs,
            source_service,
            ..
        } => {
            if let Some(service) = source_service {
                union_services(&mut calls.services, &[*service]);
            }
            for input in inputs {
                collect_expression(input, calls);
            }
        }
        Statement::GlobalDescriptorTable {
            operand,
            source_service,
            ..
        } => {
            union_services(&mut calls.services, &[*source_service]);
            collect_expression(operand, calls);
        }
        Statement::Observe { value, .. }
        | Statement::Bind { value, .. }
        | Statement::Evaluate {
            expression: value, ..
        }
        | Statement::Decompose { subject: value } => collect_expression(value, calls),
        Statement::Store {
            destination, value, ..
        } => {
            collect_expression(destination, calls);
            collect_expression(value, calls);
        }
        // Capturing an existing reference aliases its already evaluated
        // binding; its initializer's calls were charged at that earlier Bind.
        Statement::CaptureReference { .. } => {}
        Statement::Witness { .. }
        | Statement::AssemblyRegister { .. }
        | Statement::AssemblyAdjacent { .. }
        | Statement::Declare { .. } => {}
        Statement::AssemblyGraph { blocks, .. } => {
            for block in blocks {
                for statement in &block.statements {
                    collect_statement(statement, calls);
                }
            }
        }
        Statement::Dispatch {
            subject,
            arms,
            default,
            ..
        } => {
            collect_expression(subject, calls);
            for (selector, target, _) in arms {
                if let Some(condition) = selector.condition.as_deref() {
                    collect_expression(condition, calls);
                }
                collect_target(target, calls);
            }
            if let Some((target, _)) = default {
                collect_target(target, calls);
            }
        }
        Statement::Arm { guard, target, .. } => {
            if let Some(guard) = guard.condition() {
                collect_expression(guard, calls);
            }
            collect_target(target, calls);
        }
    }
}
fn collect_target<'a>(target: &'a Target, calls: &mut CallCollector<'a>) {
    if let Target::Value(value) | Target::AssemblyReturn(_, value) = target {
        collect_expression(value, calls);
    }
}
fn collect_expression<'a>(expression: &'a Expression, calls: &mut CallCollector<'a>) {
    match &expression.kind {
        E::TheoremApplication { .. } | E::Applied { .. } => {}
        E::Block {
            statements, value, ..
        } => {
            for statement in statements {
                collect_statement(statement, calls);
            }
            if let Some(value) = value {
                collect_expression(value, calls);
            }
        }
        E::Call {
            callee,
            static_reach_binding,
            forwarded_binders,
            required_contract,
            arguments,
            ..
        } => {
            let selected_parameters = if let CallTarget::Selected { callable, .. } = callee {
                let parameters = calls.parameters(callable);
                collect_expression(callable, calls);
                parameters
            } else {
                Vec::new()
            };
            let mut parameter_arguments = Vec::new();
            for (position, argument) in arguments.iter().enumerate() {
                for parameter in calls.parameters(argument) {
                    parameter_arguments.push((position, parameter));
                }
                collect_expression(argument, calls);
            }
            calls.sites.push(Use {
                static_binding: *static_reach_binding,
                forwarded_binders: forwarded_binders.as_slice(),
                selected_parameters,
                parameter_arguments,
                target: callee,
                required_contract: *required_contract,
                arguments,
            });
        }
        E::NativeBorrow {
            services, operand, ..
        } => {
            union_services(&mut calls.services, services);
            collect_expression(operand, calls);
        }
        E::RegisterAccess {
            inputs,
            source_service,
            ..
        } => {
            if let Some(service) = source_service {
                union_services(&mut calls.services, &[*service]);
            }
            for input in inputs {
                collect_expression(input, calls);
            }
        }
        E::DescriptorControl(operation) => {
            union_services(&mut calls.services, &[operation.source_service()]);
            for (input, mutates) in operation.inputs() {
                collect_expression(input, calls);
                if mutates
                    && let Some(slot) = CallCollector::slot(input)
                    && let Some(binding) = calls.parameters.get_mut(slot)
                {
                    binding.clear();
                }
            }
        }
        E::OwnedTemporary { value: base, .. }
        | E::Field { base, .. }
        | E::CollectionView { base, .. }
        | E::CollectionFixedArray { base, .. }
        | E::StorageLocation { place: base, .. }
        | E::CollectionMeasure { base, .. }
        | E::ByteSequencePredicate { base, .. }
        | E::Establish { operand: base, .. }
        | E::RequireValueIndices { operand: base, .. }
        | E::Payload { base, .. }
        | E::IsCase { subject: base, .. }
        | E::Not(base)
        | E::BitwiseNot(base)
        | E::Cast(base)
        | E::Requalify(base)
        | E::Referent(base) => collect_expression(base, calls),
        E::Borrow { place, access, .. } | E::EstablishAccessReference { place, access, .. } => {
            collect_expression(place, calls);
            // An exclusive borrower can replace the callback before its next read.
            if access.is_exclusive()
                && let Some(slot) = CallCollector::slot(place)
                && let Some(binding) = calls.parameters.get_mut(slot)
            {
                binding.clear();
            }
        }
        E::Record { fields, .. } | E::Case { fields, .. } => {
            for (_, field) in fields {
                collect_expression(field, calls);
            }
        }
        E::Match {
            subjects,
            arms,
            default,
        } => {
            for subject in subjects {
                collect_expression(&subject.value, calls);
            }
            for (selector, arm) in arms {
                if let Some(pattern) = selector.test() {
                    collect_expression(pattern, calls);
                }
                collect_expression(arm, calls);
            }
            if let Some(default) = default {
                collect_expression(default, calls);
            }
        }
        E::TestMembership {
            subject: left,
            predicate: right,
            ..
        }
        | E::Strict { left, right, .. }
        | E::ShortCircuit { left, right, .. } => {
            collect_expression(left, calls);
            collect_expression(right, calls);
        }
        E::PackedInteger {
            operands: elements, ..
        }
        | E::Array { elements } => {
            for element in elements {
                collect_expression(element, calls);
            }
        }
        E::CollectionSubslice { base, start, end } => {
            collect_expression(base, calls);
            if let Some(start) = start {
                collect_expression(start, calls);
            }
            if let Some(end) = end {
                collect_expression(end, calls);
            }
        }
        E::Index { base, index } | E::ByteElement { base, index, .. } => {
            collect_expression(base, calls);
            collect_expression(index, calls);
        }
        E::Atomic(operation) => {
            for operand in operation.inputs() {
                collect_expression(operand, calls);
            }
        }
        E::SavedSubject(_)
        | E::Zero
        | E::Float(_)
        | E::ErasedApplication(_)
        | E::ScalarApplication { .. }
        | E::ByteLiteral(_)
        | E::Integer(_)
        | E::WideInteger(_)
        | E::Boolean(_)
        | E::Slot(_)
        | E::MachineValue { .. } => {}
    }
}

impl Program<'_> {
    pub(crate) fn prepare_service_bindings(
        &mut self,
        context: MachineId,
    ) -> Checked<Vec<(ServiceReachId, semantic_vocabulary::ServiceId)>> {
        let mut roots = Vec::new();
        for (_, row) in self.callables.contracts.iter() {
            source_roots(&row.envelope, &mut roots);
        }
        for (_, row) in self.callables.envelopes.iter() {
            if let Some(row) = row {
                source_roots(row, &mut roots);
            }
        }
        for row in self.declarations.values() {
            source_roots(&row.envelope, &mut roots);
        }
        for (_, row) in self.boundaries.rows.iter() {
            source_roots(&row.envelope, &mut roots);
        }
        for row in &self.external_providers.rows {
            source_roots(&row.envelope, &mut roots);
        }
        self.static_contracts.service_roots(&mut roots);
        let roots = crate::publication::reach::source_closure(self.typed, context, &roots)?;
        let mut bindings = Vec::with_capacity(roots.len());
        for source in roots {
            let id = self.applied_source_service(context, source)?;
            bindings.push((source, id));
        }
        Ok(bindings)
    }

    pub(crate) fn service_map(
        &mut self,
        context: MachineId,
    ) -> Checked<crate::publication::reach::ServiceMap> {
        let bindings = self.prepare_service_bindings(context)?;
        let services = if self.services.is_empty() {
            if !bindings.is_empty() {
                return Err(unavailable(
                    context,
                    "service binding has no namespace declaration",
                ));
            }
            crate::publication::reach::ServiceMap::default()
        } else {
            let catalog = self
                .shared
                .calling_catalog(self.typed, self.purpose)
                .as_ref()
                .map(std::sync::Arc::clone)
                .map_err(|reason| unavailable(context, reason.clone()))?;
            let catalog = catalog
                .bind(
                    crate::source_state::provider_declarations::ProviderPlanningContext::new(
                        self.typed,
                        self.purpose,
                    ),
                )
                .map_err(|error| unavailable(context, error.message))?;
            crate::publication::reach::ServiceMap::prepare(
                self.typed,
                context,
                &self.services,
                bindings,
                catalog,
            )?
        };
        let contracts = self.callables.contracts.keys().collect::<Vec<_>>();
        for contract in contracts {
            let row = self.callables.contracts.get_mut(contract).ok_or_else(|| {
                unavailable(
                    context,
                    "callable contract disappeared while projecting its envelope",
                )
            })?;
            row.signature.reaches =
                crate::Ceiling::Authored(services.row(context, &row.envelope.service_reach)?);
            row.signature.invokes = crate::Ceiling::Authored(
                services
                    .envelope(context, &row.envelope)?
                    .invocations
                    .into_iter()
                    .filter_map(|entry| match entry {
                        terminal_psi::TerminalCallableInvocation::Service(service) => Some(service),
                        terminal_psi::TerminalCallableInvocation::Parameter(_)
                        | terminal_psi::TerminalCallableInvocation::ProjectedParameter { .. } => {
                            None
                        }
                    })
                    .collect(),
            );
        }
        let boundaries = self.boundaries.rows.keys().collect::<Vec<_>>();
        for boundary in boundaries {
            let row = self.boundaries.rows.get_mut(boundary).ok_or_else(|| {
                unavailable(
                    context,
                    "boundary disappeared while projecting its envelope",
                )
            })?;
            row.signature.reaches =
                crate::Ceiling::Authored(services.row(context, &row.envelope.service_reach)?);
            row.signature.invokes = crate::Ceiling::Authored(
                services
                    .envelope(context, &row.envelope)?
                    .invocations
                    .into_iter()
                    .filter_map(|entry| match entry {
                        terminal_psi::TerminalCallableInvocation::Service(service) => Some(service),
                        terminal_psi::TerminalCallableInvocation::Parameter(_)
                        | terminal_psi::TerminalCallableInvocation::ProjectedParameter { .. } => {
                            None
                        }
                    })
                    .collect(),
            );
        }
        Ok(services)
    }
}
fn source_roots(envelope: &SourceEnvelope, roots: &mut Vec<ServiceReachId>) {
    roots.extend_from_slice(&envelope.service_reach);
    roots.extend(
        envelope
            .invocations
            .iter()
            .filter_map(|target| match target {
                Invocation::Service(service) => Some(*service),
                Invocation::Parameter(_) | Invocation::ProjectedParameter { .. } => None,
            }),
    );
}

use crate::source_state::trait_definition::{AppliedTraitScope, TraitApplicationArguments};
use semantic_vocabulary::ServiceId;

use crate::Unserved;

impl<'t> Program<'t> {
    pub(in crate::read) fn service(
        &mut self,
        caller: MachineId,
        scope: AppliedTraitScope<'t>,
    ) -> Checked<ServiceId> {
        let unavailable = |reason| refuse_at(caller, Unserved::Declaration(reason));
        if !scope.declaration.is_boundary {
            return Err(unavailable(
                "ordinary trait cannot declare a service identity",
            ));
        }
        if let Some((service, _)) = self
            .services
            .iter()
            .find(|(_, (known, _))| known.same_application(self.typed, &scope))
        {
            return Ok(service);
        }
        if self.resolving_services.contains(&scope.declaration.symbol) {
            return Err(unavailable("cyclic applied service parent declarations"));
        }
        if scope.portable_application_identity(self.typed).is_none() {
            return Err(unavailable(
                "service has no complete exact application identity",
            ));
        }
        self.resolving_services.push(scope.declaration.symbol);
        let parents: Checked<Vec<ServiceId>> = (|| {
            let declared = scope.parent_scopes(self.typed).map_err(unavailable)?;
            let mut services = Vec::new();
            let mut has_ordinary_parent = false;
            for parent in declared {
                if parent.declaration.is_boundary {
                    services.push(self.service(caller, parent)?);
                } else {
                    has_ordinary_parent = true;
                }
            }
            if has_ordinary_parent {
                self.require_boundary_parent_contract(caller, &scope)?;
            }
            Ok(services)
        })();
        self.resolving_services.pop();
        let mut parents = parents?;
        parents.sort_unstable();
        parents.dedup();
        // Service lineage retains the exact application as metadata. Contract
        // readers separately admit the source headers they actually check.
        Ok(self.services.push((scope, parents)))
    }

    /// Whether a witness must read row `id`'s body even when its callee
    /// summary is known. Publication needs the body of a requirement, a
    /// provider selection and a selected calling policy, whose plan it
    /// evaluates as the boundary's ABI promise.
    pub(crate) fn keeps_witness_body(&self, id: MachineId) -> bool {
        self.requirements.contains(&id)
            || !self.row_is_read(id)
            || self
                .selections
                .iter()
                .any(|selected| selected.implementation == id)
            || self.calling_policy_bodies.contains(&id)
            || self.static_contracts.conformances.iter().any(|question| {
                matches!(question.implementation, SourceImplementation::Machine(body) if body == id)
            })
    }

    /// Replace a witness's closed transitive callee with a bodyless requirement
    /// seeded from its already-checked compilation summary (`CalleeSummary`).
    /// Returns `false` when the callee must still read its body
    /// (`keeps_witness_body`).
    pub(crate) fn stub_witness_callee(
        &mut self,
        id: MachineId,
        summaries: &crate::CalleeSummaries,
    ) -> Checked<bool> {
        use crate::body::{CrashCeiling, Termination};

        if self.keeps_witness_body(id) {
            return Ok(false);
        }
        let symbol = *terminal_check_tables::row(&self.symbols, id, id, Construct::Machine)?;
        let Some(summary) = summaries.get(symbol) else {
            return Ok(false);
        };
        let Some(machine) = self.typed.machine_by_symbol(symbol) else {
            return Ok(false);
        };
        if self.is_family_theorem(machine) {
            return Ok(false);
        }
        let signature =
            terminal_check_tables::row(&self.signatures, id, id, Construct::Machine)?.clone();
        let takes_borrow = !signature.borrowed.is_empty()
            || signature
                .parameters
                .iter()
                .any(|parameter| self.value_has_borrowed_leaf(*parameter));
        if signature.result.is_some_and(|result| {
            self.value_has_borrowed_leaf(result)
                && (takes_borrow || !self.value_borrowed_leaves_are_shared_byte_views(result))
        }) {
            return Ok(false);
        }
        // A bodyless requirement invalidates all mutable arguments. The root
        // must check this callee under its declared inputs. Keep any narrower
        // write frame on the root body. A witness needing its field precision
        // can still be judged with the concrete callee.
        let mutable = signature
            .borrowed
            .iter()
            .any(|borrowed| borrowed.access == language_core::ReferenceAccess::Mutable);
        if mutable
            && (summaries.mutable_stubs.is_none()
                || summary.fixed_root_body.is_none()
                || self.rigid
                || crate::is_generic_template(self.typed, machine)
                || signature.borrowed.iter().any(|formal| {
                    formal.access != language_core::ReferenceAccess::Shared
                        && !signature
                            .parameters
                            .get(formal.position)
                            .is_some_and(|value| {
                                self.writable_referent_is_loan_free(*value, formal.referent)
                            })
                }))
        {
            return Ok(false);
        }
        if matches!(signature.crashes, CrashCeiling::Inferred)
            && !summary.crash_routes.iter().all(|bucket| {
                bucket
                    .alternatives
                    .iter()
                    .all(|guard| matches!(guard, terminal_psi::CrashRouteGuard::Truth))
            })
        {
            return Ok(false);
        }
        if matches!(signature.termination, Termination::Silent)
            && matches!(
                &summary.envelope.termination,
                TerminalCallableTermination::Terminates { premises } if !premises.is_empty()
            )
        {
            return Ok(false);
        }

        if mutable && let Some(used) = &summaries.mutable_stubs {
            used.store(true, std::sync::atomic::Ordering::Relaxed);
            if !summary.fixed_inputs_and_full_write_ceiling
                && let Some(body) = summary.fixed_root_body
            {
                self.root_witness_callees.push((
                    id,
                    body,
                    signature.clone(),
                    summary.fixed_root_write_frame.clone().flatten(),
                ));
            }
        }
        let summary_reaches = if matches!(signature.reaches, crate::Ceiling::Inferred) {
            let mut reaches = summary
                .envelope
                .service_reach
                .iter()
                .map(|source| self.applied_source_service(id, *source))
                .collect::<Checked<Vec<_>>>()?;
            reaches.sort_unstable();
            reaches.dedup();
            Some(reaches)
        } else {
            None
        };
        let summary_invokes = if matches!(signature.invokes, crate::Ceiling::Inferred) {
            let mut entries = summary
                .envelope
                .invocations
                .iter()
                .filter_map(|entry| match entry {
                    Invocation::Service(service) => Some(*service),
                    Invocation::Parameter(_) | Invocation::ProjectedParameter { .. } => None,
                })
                .map(|source| self.applied_source_service(id, source))
                .collect::<Checked<Vec<_>>>()?;
            entries.sort_unstable();
            entries.dedup();
            Some(entries)
        } else {
            None
        };

        let existing_policy = self
            .declared_envelope_policies
            .get(id)
            .and_then(Option::as_ref)
            .cloned();
        let policy_reach = if summary_reaches.is_some() {
            Some(summary.envelope.service_reach.clone())
        } else if let Some(policy) = &existing_policy {
            policy.reach.clone()
        } else {
            crate::publication::reach::written_ceiling(self.typed, id, symbol)?
        };
        let policy_invokes = if summary_invokes.is_some() {
            summary.envelope.invocations.clone()
        } else if let Some(policy) = &existing_policy {
            policy.invokes.clone().unwrap_or_default()
        } else {
            let authored = self
                .typed
                .signature_invokes
                .span(machine.invokes)
                .ok_or_else(|| unavailable(id, "named invocation permission span is stale"))?;
            if authored.is_empty() {
                Vec::new()
            } else {
                let states = self
                    .typed
                    .machine_states
                    .span(machine.states)
                    .ok_or_else(|| unavailable(id, "named callable has a stale state span"))?;
                let Some([state]) = states.as_array() else {
                    return Err(unavailable(
                        id,
                        "named callable needs one exact entry state",
                    ));
                };
                let parameters = self
                    .typed
                    .state_parameters
                    .span(state.parameters)
                    .ok_or_else(|| unavailable(id, "named callable has a stale parameter span"))?;
                invocations(self.typed, id, authored, parameters)?
            }
        };

        let signature_mut = self
            .signatures
            .get_mut(id)
            .ok_or_else(|| unavailable(id, "stubbed callee has no retained signature"))?;
        if let Some(reaches) = summary_reaches {
            signature_mut.reaches = crate::Ceiling::Authored(reaches);
        }
        if let Some(invokes) = summary_invokes {
            signature_mut.invokes = crate::Ceiling::Authored(invokes);
        }
        if matches!(signature_mut.crashes, CrashCeiling::Inferred) {
            signature_mut.crashes = CrashCeiling::Authored(summary.crash_routes.clone());
        }
        if signature_mut.operational.suspension.is_none() {
            signature_mut.operational.suspension = Some(summary.envelope.suspends);
        }
        if signature_mut.operational.blocking.is_none() {
            signature_mut.operational.blocking = Some(summary.envelope.blocks);
        }
        if matches!(signature_mut.termination, Termination::Silent)
            && matches!(
                summary.envelope.termination,
                TerminalCallableTermination::Terminates { .. }
            )
        {
            signature_mut.termination = Termination::Promised;
        }
        let policy_termination = match signature_mut.termination {
            Termination::Promised => TerminalCallableTermination::Terminates {
                premises: Vec::new(),
            },
            Termination::Silent => TerminalCallableTermination::NotGuaranteed,
        };
        let policy = Policy {
            reach: policy_reach,
            invokes: Some(policy_invokes),
            suspends: signature_mut.operational.suspension,
            blocks: signature_mut.operational.blocking,
            termination: policy_termination,
        };
        while self.declared_envelope_policies.len() < id.get() as usize {
            self.declared_envelope_policies.push(None);
        }
        *self
            .declared_envelope_policies
            .get_mut(id)
            .ok_or_else(|| unavailable(id, "stubbed callee lost its source policy coordinate"))? =
            Some(policy);
        if !summary.completes_normally && !self.non_returning_requirements.contains(&id) {
            self.non_returning_requirements.push(id);
        }
        if !self.requirements.contains(&id) {
            self.requirements.push(id);
        }
        Ok(true)
    }

    /// A bodyless mutable call must not hide a loan stored into its caller.
    /// A slice loan allows writes to the elements rather than the descriptor.
    fn writable_referent_is_loan_free(
        &self,
        value: ValueType,
        referent: crate::body::BorrowedReferent,
    ) -> bool {
        if referent == crate::body::BorrowedReferent::Slice {
            let ValueType::Record(record, ..) = value else {
                return false;
            };
            return self
                .records
                .get(record)
                .is_some_and(|row| match &row.shape {
                    StorageShape::ByteSequence(_) => true,
                    StorageShape::ElementView { element, .. } => {
                        !self.record_has_borrowed_leaf(*element)
                    }
                    _ => false,
                });
        }
        !self.value_has_borrowed_leaf(value)
    }

    fn value_has_borrowed_leaf(&self, value: ValueType) -> bool {
        match value {
            ValueType::Scalar(..) => false,
            ValueType::Rigid(_) => true,
            ValueType::Record(record, ..) => self.record_has_borrowed_leaf(record),
        }
    }

    fn record_has_borrowed_leaf(&self, record: semantic_vocabulary::StructuralTypeId) -> bool {
        let Some(row) = self.records.get(record) else {
            return true;
        };
        match &row.shape {
            StorageShape::Opaque
            | StorageShape::TypeParameter(_)
            | StorageShape::Reference { .. }
            | StorageShape::BorrowingOpaque { .. }
            | StorageShape::ElementView { .. } => true,
            StorageShape::ByteSequence(carrier) => matches!(
                carrier,
                terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                    | terminal_psi::ByteSequenceCarrier::BoundedView { .. }
            ),
            StorageShape::FixedArray { element, .. } => self.record_has_borrowed_leaf(*element),
            StorageShape::Record(fields) => fields
                .iter()
                .any(|field| self.value_has_borrowed_leaf(field.value_type)),
            StorageShape::Sum(cases) => cases.iter().any(|case| {
                case.fields
                    .iter()
                    .any(|field| self.value_has_borrowed_leaf(field.value_type))
            }),
            StorageShape::AtomicCell(_) | StorageShape::PrimitiveScalar { .. } => false,
        }
    }

    fn value_borrowed_leaves_are_shared_byte_views(&self, value: ValueType) -> bool {
        match value {
            ValueType::Scalar(..) => true,
            ValueType::Rigid(_) => false,
            ValueType::Record(record, ..) => {
                self.record_borrowed_leaves_are_shared_byte_views(record)
            }
        }
    }

    fn record_borrowed_leaves_are_shared_byte_views(
        &self,
        record: semantic_vocabulary::StructuralTypeId,
    ) -> bool {
        let Some(row) = self.records.get(record) else {
            return false;
        };
        match &row.shape {
            StorageShape::Opaque
            | StorageShape::TypeParameter(_)
            | StorageShape::Reference { .. }
            | StorageShape::BorrowingOpaque { .. }
            | StorageShape::ElementView { .. } => false,
            StorageShape::ByteSequence(carrier) => matches!(
                carrier,
                terminal_psi::ByteSequenceCarrier::BoundedOwned { .. }
                    | terminal_psi::ByteSequenceCarrier::BorrowedView {
                        access: Some(terminal_psi::StructuralAccess::SharedBorrow),
                    }
            ),
            StorageShape::FixedArray { element, .. } => {
                self.record_borrowed_leaves_are_shared_byte_views(*element)
            }
            StorageShape::Record(fields) => fields
                .iter()
                .all(|field| self.value_borrowed_leaves_are_shared_byte_views(field.value_type)),
            StorageShape::Sum(cases) => cases.iter().all(|case| {
                case.fields
                    .iter()
                    .all(|field| self.value_borrowed_leaves_are_shared_byte_views(field.value_type))
            }),
            StorageShape::AtomicCell(_) | StorageShape::PrimitiveScalar { .. } => true,
        }
    }

    fn applied_source_service(
        &mut self,
        caller: MachineId,
        source: ServiceReachId,
    ) -> Checked<ServiceId> {
        let typed = self.typed;
        let scope = typed.service_reach_scope(source).ok_or_else(|| {
            let name = typed
                .service_reaches
                .definition(source)
                .map_or("<absent>", |row| row.name.as_str());
            unavailable(
                caller,
                format!("boundary service `{name}` requires its complete declared application"),
            )
        })?;
        self.service(caller, scope)
    }

    pub(in crate::read) fn declared_service(
        &mut self,
        caller: MachineId,
        owner: &'t crate::source_state::trait_definition::TraitDefinition,
    ) -> Checked<ServiceId> {
        let scope = AppliedTraitScope::new(
            self.typed,
            owner,
            TraitApplicationArguments {
                lexical_owner: owner.symbol,
                enclosing_data_applications: &[],
                arguments: &[],
                lifetimes: &[],
            },
        )
        .ok_or_else(|| {
            refuse_at(
                caller,
                Unserved::Declaration("boundary service needs its complete applied declaration"),
            )
        })?;
        self.service(caller, scope)
    }

    pub(in crate::read) fn reach_ceiling(
        &mut self,
        caller: MachineId,
        owner: symbols::SymbolHandle,
        row: ServiceReachRowId,
    ) -> Checked<crate::Ceiling> {
        let Some(sources) =
            crate::publication::reach::authored_source_ceiling(self.typed, caller, owner, row)?
        else {
            return Ok(crate::Ceiling::Inferred);
        };
        let mut services = sources
            .into_iter()
            .map(|source| self.applied_source_service(caller, source))
            .collect::<Checked<Vec<_>>>()?;
        services.sort_unstable();
        services.dedup();
        Ok(crate::Ceiling::Authored(services))
    }

    /// Prepare each selected callable and its binder ceiling in the same
    /// catalog as the executable body. An unused binding needs its own
    /// checked declaration but contributes no call or service reach.
    pub(crate) fn application_binders(
        &mut self,
        owner: MachineId,
    ) -> Checked<crate::declare::BinderReach> {
        let symbol = self.machine_symbol(owner)?;
        self.application_binders_for(owner, symbol)
    }

    /// A callable passed to a bodyless operation needs its checked body too.
    /// The context locates diagnostics; the selected declaration owns the binders.
    pub(in crate::read) fn application_binders_for(
        &mut self,
        owner: MachineId,
        symbol: symbols::SymbolHandle,
    ) -> Checked<crate::declare::BinderReach> {
        use crate::source_state::static_applications::StaticMachineBindingValue;

        let typed = self.typed;
        let unserved = |what| refuse_at(owner, Unserved::Declaration(what));
        let Some(instantiation) = typed.machine_instantiation(symbol).map_err(unserved)? else {
            return Ok(Vec::new());
        };
        let bindings = typed
            .expression_table
            .static_machine_application_bindings(instantiation.binding_application());
        let mut bounds = Vec::new();
        for binding in bindings {
            let StaticMachineBindingValue::Machine(argument) = &binding.value else {
                continue;
            };
            let contract = typed
                .retained_static_machine_contract(binding.parameter)
                .ok_or_else(|| unserved("a static callback binding has no source requirement"))?;
            let signature = contract.signature();
            let bound =
                match self.reach_ceiling(owner, signature.symbol, signature.service_reach_row)? {
                    crate::Ceiling::Inferred => None,
                    crate::Ceiling::Authored(bound) => Some(bound),
                };
            let selected = typed
                .machine_by_symbol(argument.symbol)
                .or_else(|| {
                    typed
                        .unique_machine_by_entry_state_symbol(argument.symbol)
                        .map(|(machine, _)| machine)
                })
                .ok_or_else(|| {
                    unserved("a static callback binding has no exact selected machine")
                })?;
            if typed.machine_callable_parameters(selected).is_empty() {
                if let Some((declaring_trait, _)) = typed.trait_machine_signature(signature.symbol)
                    && declaring_trait.is_boundary
                {
                    self.provider(selected.symbol, declaring_trait.symbol, signature.symbol)?;
                } else {
                    self.machine(selected.symbol)?;
                }
            }
            bounds.push((binding.parameter, bound));
        }
        Ok(bounds)
    }

    /// What a header says about synchronous entry: its `invokes` rows as
    /// the requirement identities they name. `bodyless` is a requirement,
    /// boundary or not.
    ///
    /// effects.md, "Direct synchronous invocation": on a checked body an
    /// omitted clause means "Infer and publish its entries" and a written
    /// one bounds them; on a bodyless requirement omission is "No
    /// synchronous entry", an empty written row. "A row names a parameter
    /// path or a requirement identity." A parameter path stands for the
    /// binding a call supplies, so charging a caller for it needs the
    /// actual substituted at each call. The complete SourceEnvelope retains
    /// that origin while this signature row records only service entries.
    pub(in crate::read) fn entry_ceiling(
        &mut self,
        caller: MachineId,
        rows: arena::RootRows<'_, crate::source_state::signature::AuthoredInvocation>,
        parameters: arena::RootRows<'_, crate::source_state::signature::StateParameter>,
        bodyless: bool,
    ) -> Checked<crate::Ceiling> {
        use crate::source_state::signature::AuthoredInvocationTarget as Named;
        if rows.is_empty() && !bodyless {
            return Ok(crate::Ceiling::Inferred);
        }
        let mut entries = Vec::with_capacity(rows.len());
        for row in rows {
            match row.target {
                Named::AppliedService(service) => {
                    entries.push(self.applied_source_service(caller, service)?);
                }
                Named::Service(symbol) => {
                    let source = self
                        .typed
                        .service_reaches
                        .id_for_symbol(symbol)
                        .ok_or_else(|| {
                            unavailable(
                                caller,
                                "the named effect does not select a boundary service",
                            )
                        })?;
                    entries.push(self.applied_source_service(caller, source)?);
                }
                Named::Parameter { ordinal, symbol }
                    if symbol.is_valid()
                        && parameters
                            .get(ordinal as usize)
                            .is_some_and(|formal| formal.symbol == symbol) =>
                {
                    // The full envelope retains this exact formal origin;
                    // this header row is only its service projection.
                }
                Named::Parameter { .. } => {
                    return Err(refuse_at(
                        caller,
                        Unserved::Machine("invokes has no exact formal origin"),
                    ));
                }
                // "A row names a parameter path or a requirement identity",
                // and typing found that nothing the row's source can see
                // has its name, so it names neither in every program. A
                // row whose name something visible has may name one where
                // typing does not follow it yet.
                Named::Undeclared => {
                    return Err(crate::reject(
                        caller,
                        crate::SourceOrigin::of(row.source_span),
                        format!(
                            "`invokes {}` names no parameter and no requirement: a name no declaration visible \
                             here has is an error wherever it appears",
                            row.name.as_str()
                        ),
                    ));
                }
                Named::Unresolved => {
                    return Err(refuse_at(
                        caller,
                        Unserved::Typing(
                            "invokes naming a declaration typing does not select as a requirement",
                        ),
                    ));
                }
            }
        }
        entries.sort_unstable();
        entries.dedup();
        Ok(crate::Ceiling::Authored(entries))
    }

    /// Notes that a Build selection awaits a provider for `service`.
    pub(in crate::read) fn awaits(&mut self, service: ServiceId) {
        if !self.readiness.contains(&service) {
            self.readiness.push(service);
        }
    }

    /// The trait that declares each awaited requirement, by its exact
    /// owner's identity, interned in `module`. The provider the Build host
    /// later installs is matched on this identity and on the application
    /// identity of the service row, so both are the ones a provider's own
    /// module states for the same declarations.
    pub(crate) fn publish_readiness(
        &self,
        caller: MachineId,
        module: &mut TerminalModule,
    ) -> Checked<Vec<(ServiceId, terminal_psi::NominalDeclarationIdentity)>> {
        if self.readiness.is_empty() {
            return Ok(Vec::new());
        }
        let unavailable = |reason| refuse_at(caller, Unserved::Declaration(reason));
        let sources = source_admission::source_identity::toolchain_source_identities(
            self.typed.symbols.source_files(),
        )
        .map_err(|_| {
            unavailable("an awaited requirement has a toolchain source with no exact identity")
        })?;
        let mut identities = std::mem::take(&mut module.identities).into_builder();
        let rows = self
            .readiness
            .iter()
            .map(|service| {
                let (scope, _) = self
                    .services
                    .get(*service)
                    .ok_or("an awaited requirement lost its service row")?;
                crate::declare::nominal(
                    self.typed,
                    &sources,
                    scope.declaration.symbol,
                    &mut identities,
                )
                .map(|identity| {
                    (
                        *service,
                        terminal_psi::NominalDeclarationIdentity::new(identity),
                    )
                })
            })
            .collect::<Result<Vec<_>, &'static str>>();
        module.identities = identities.build();
        rows.map_err(unavailable)
    }
}
