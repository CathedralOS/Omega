// Support module validating installed interrupt arrival helpers, unchanged
// acknowledgement/permit token forwarding, and controller completion ordering.

use std::collections::VecDeque;

use arena::{IdTable, NumericId};
use language_core::static_interrupts::StaticInterruptOperation;
use semantic_vocabulary::{InvocationSite, MachineId, OperationId, StructuralTypeId};
use terminal_psi::{
    OperationKind, OperationResult, StructuralAccess, StructuralArgument, StructuralTypeShape,
    TerminalAffineCleanupAction, TerminalInstalledInterruptRegistration, TerminalMachine,
    TerminalMachineResult, TerminalModule, Terminator,
};
use terminal_semantics::descriptor_results::{
    self, DescriptorMachine, ValueIdentityAnalysis, ValueIdentitySeed,
};
use terminal_semantics::synchronous_calls::SynchronousCallGraph;

use crate::AdmittedInstalledInterruptHelper;
mod completion;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Token {
    Acknowledgement,
    Permit {
        machine: MachineId,
        begin: OperationId,
        completed: bool,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Invocation {
    machine: MachineId,
    parameters: Vec<(usize, Token)>,
}

/// Open-addressed FNV-1a set of visited `Invocation` states without dense-ID maps,
/// eliminating `O(V^2)` `Vec::insert` shifts during arrival-closure exploration while
/// avoiding bucket allocations when a closure visits at most 8 states.
#[derive(Default)]
struct InvocationVisitedSet {
    entries: Vec<Invocation>,
    buckets: Vec<u32>,
}

impl InvocationVisitedSet {
    const EMPTY: u32 = u32::MAX;
    const LINEAR_THRESHOLD: usize = 8;

    fn hash_invocation(invocation: &Invocation) -> u64 {
        let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
        let mix = |accumulator: &mut u64, value: u64| {
            for byte in value.to_le_bytes() {
                *accumulator ^= u64::from(byte);
                *accumulator = accumulator.wrapping_mul(0x0000_0100_0000_01b3);
            }
        };
        mix(&mut hash, invocation.machine.get());
        mix(&mut hash, invocation.parameters.len() as u64);
        for &(param, token) in &invocation.parameters {
            mix(&mut hash, param as u64);
            match token {
                Token::Acknowledgement => mix(&mut hash, 1),
                Token::Permit {
                    machine,
                    begin,
                    completed,
                } => {
                    mix(&mut hash, 2);
                    mix(&mut hash, machine.get());
                    mix(&mut hash, begin.get());
                    mix(&mut hash, u64::from(completed));
                }
            }
        }
        hash
    }

    fn rebuild(&mut self, capacity: usize) {
        let table_len = capacity.next_power_of_two().max(32);
        self.buckets.clear();
        self.buckets.resize(table_len, Self::EMPTY);
        let mask = table_len - 1;
        for (index, entry) in self.entries.iter().enumerate() {
            let mut slot = (Self::hash_invocation(entry) as usize) & mask;
            while self.buckets[slot] != Self::EMPTY {
                slot = (slot + 1) & mask;
            }
            self.buckets[slot] = index as u32;
        }
    }

    /// Returns `true` if `invocation` was not yet visited and records it.
    fn insert(&mut self, invocation: &Invocation) -> bool {
        if self.buckets.is_empty() {
            if self.entries.iter().any(|existing| existing == invocation) {
                return false;
            }
            self.entries.push(invocation.clone());
            if self.entries.len() > Self::LINEAR_THRESHOLD {
                self.rebuild(32);
            }
            return true;
        }
        if (self.entries.len() + 1) * 10 >= self.buckets.len() * 7 {
            self.rebuild(self.buckets.len() * 2);
        }
        let mask = self.buckets.len() - 1;
        let mut slot = (Self::hash_invocation(invocation) as usize) & mask;
        loop {
            let existing = self.buckets[slot];
            if existing == Self::EMPTY {
                let index = self.entries.len() as u32;
                self.entries.push(invocation.clone());
                self.buckets[slot] = index;
                return true;
            }
            if &self.entries[existing as usize] == invocation {
                return false;
            }
            slot = (slot + 1) & mask;
        }
    }
}

struct Root<'a> {
    registration: &'a TerminalInstalledInterruptRegistration,
    context: StructuralTypeId,
    completion: MachineId,
}

#[derive(Default)]
struct Associations {
    helpers: Vec<AdmittedInstalledInterruptHelper>,
    calls: Vec<(MachineId, Option<InvocationSite>, MachineId)>,
}

pub(super) fn validate(
    input: &crate::AdmissionSource<'_>,
    request: &crate::ProviderAdmissionRequest<'_, '_>,
    entry_custody: &crate::callback_entries::PreparedEntries<'_>,
    call_graph: &terminal_semantics::synchronous_calls::SynchronousCallGraph<'_>,
    reached_operations: &[super::OperationSite],
) -> Result<Vec<AdmittedInstalledInterruptHelper>, String> {
    let module = input.module();
    if module
        .interfaces
        .installed_interrupt_registrations
        .is_empty()
    {
        return Ok(Vec::new());
    }
    let bodies = &entry_custody.bodies;
    if reached_operations.windows(2).any(|pair| pair[0] >= pair[1]) {
        return Err("reached interrupt operation is duplicated".into());
    }
    let reached_machines = membership(
        &input
            .plan()
            .functions
            .iter()
            .map(|body| body.machine)
            .collect::<Vec<_>>(),
    )?;
    let mut occurrences: Vec<_> = request
        .callback_occurrences
        .iter()
        .map(|occurrence| (occurrence.application_index(), occurrence))
        .collect();
    if occurrences.len() > 1
        && !occurrences.is_sorted_by_key(|(application_index, _)| *application_index)
    {
        occurrences.sort_by_key(|(application_index, _)| *application_index);
    }
    let mut write = 0;
    for read in 0..occurrences.len() {
        if write > 0 && occurrences[write - 1].0 == occurrences[read].0 {
            occurrences[write - 1] = occurrences[read];
        } else {
            occurrences[write] = occurrences[read];
            write += 1;
        }
    }
    occurrences.truncate(write);
    let lookup_occurrence = |application_index: u32| {
        occurrences
            .binary_search_by_key(&application_index, |(entry_index, _)| *entry_index)
            .ok()
            .map(|entry_position| occurrences[entry_position].1)
    };
    let registrations: Vec<_> = module
        .interfaces
        .installed_interrupt_registrations
        .iter()
        .filter(|registration| {
            reached_operations
                .binary_search(&(registration.machine, registration.operation))
                .is_ok()
                || registration.callbacks.iter().any(|callback| {
                    lookup_occurrence(callback.application_index).is_some_and(|occurrence| {
                        reached_machines
                            .get(occurrence.callback_thunk_artifact().entry())
                            .is_some_and(Option::is_some)
                    })
                })
        })
        .collect();
    if registrations.is_empty() {
        return Ok(Vec::new());
    }
    let roots = registrations
        .iter()
        .flat_map(|registration| {
            let registration_reached = reached_operations
                .binary_search(&(registration.machine, registration.operation))
                .is_ok();
            registration
                .callbacks
                .iter()
                .map(move |callback| (registration_reached, callback))
        })
        .filter_map(|(registration_reached, callback)| {
            match lookup_occurrence(callback.application_index) {
                Some(occurrence) => {
                    let entry = occurrence.callback_thunk_artifact().entry();
                    (registration_reached || entry == input.plan().entry).then_some(Ok(entry))
                }
                None => Some(Err(
                    "installed handler has no retained executable occurrence",
                )),
            }
        })
        .collect::<Result<Vec<_>, _>>()?;
    let invocations = Calls::new(
        module,
        bodies,
        call_graph,
        roots
            .iter()
            .copied()
            .chain(input.plan().functions.iter().map(|body| body.machine)),
    )?;
    let handler_closure = invocations.reachable_from(roots)?;
    let graph = descriptor_results::terminal_reference_graph_from(module, handler_closure)
        .map_err(|error| format!("arrival reference closure is incomplete: {error:?}"))?;
    let mut associations = Associations::default();
    let mut identities: IdTable<MachineId, Option<ValueIdentityAnalysis<'_>>> =
        bodies.map(|_, _| None);
    let mut orders: IdTable<MachineId, Option<ExecutionOrder<'_>>> = bodies.map(|_, _| None);
    for registration in registrations {
        let registration_reached = reached_operations
            .binary_search(&(registration.machine, registration.operation))
            .is_ok();
        let acknowledgement_entry = acknowledgement_entry(
            module,
            registration,
            request.profile,
            request.installed_calling,
        )?;
        let declaration = module
            .boundary_machine(registration.installer)
            .ok_or("installation lost its core boundary")?;
        if declaration
            .declaration
            .as_ref()
            .and_then(|declaration| declaration.execution.static_interrupt_operation())
            != Some(StaticInterruptOperation::Install)
            || !matches!(declaration.structural_parameters.len(), 6 | 7)
        {
            return Err(
                "installation does not have the authenticated six- or seven-operand contract"
                    .into(),
            );
        }
        let root = Root {
            registration,
            context: declaration.structural_parameters[5].structural_type,
            completion: selected_body(module, registration.machine, registration.operation, 3)?,
        };
        let completion = bodies
            .get(root.completion)
            .and_then(|body| *body)
            .ok_or("installation completion body is missing")?;
        if completion.result != terminal_psi::TerminalMachineResult::Unit
            || !completion.contract.crash_routes.is_empty()
        {
            return Err(
                "installation completion must return Unit without a recoverable crash route".into(),
            );
        }
        let [acknowledgement] = completion.structural_parameters.as_slice() else {
            return Err("installation completion lost its one acknowledgement formal".into());
        };
        if acknowledgement.access != StructuralAccess::Owned || !completion.parameters.is_empty() {
            return Err(
                "installation completion changed its owned acknowledgement contract".into(),
            );
        }
        let policy = completion::Policy::new(module, registration)?;
        for callback in &registration.callbacks {
            let occurrence = lookup_occurrence(callback.application_index)
                .ok_or("installed handler has no retained executable occurrence")?;
            if !registration_reached
                && occurrence.callback_thunk_artifact().entry() != input.plan().entry
            {
                continue;
            }
            if callback.registrar_machine != registration.machine
                || callback.registrar != registration.operation
                || occurrence.terminal_operation() != registration.operation
            {
                return Err("installed handler occurrence names another installation".into());
            }
            let body = bodies
                .get(occurrence.callback_thunk_artifact().entry())
                .and_then(|body| *body)
                .ok_or("installed handler body is missing")?;
            entry_custody.admit(callback, occurrence)?;
            if !body.declaration.as_ref().is_some_and(|declaration| {
                declaration.same_identity_as(&module.identities, &callback.body, &module.identities)
            }) {
                return Err("installed arrival changed its exact checked handler body".into());
            }
            let is_ack_handler = body.structural_parameters.len() == 1
                && body.structural_parameters[0].access == StructuralAccess::Owned
                && body.structural_parameters[0].structural_type == acknowledgement.structural_type;
            let parameters = if callback.application_index == acknowledgement_entry {
                if !is_ack_handler {
                    return Err("the x86 context recovery slot does not supply the exact owned acknowledgement contract".into());
                }
                vec![(0, Token::Acknowledgement)]
            } else if is_ack_handler {
                vec![(0, Token::Acknowledgement)]
            } else {
                Vec::new()
            };
            if is_ack_handler {
                policy.verify(module, &invocations, body)?;
            }
            check_closure(
                module,
                &graph,
                &mut identities,
                &mut orders,
                bodies,
                &invocations,
                &root,
                callback.application_index,
                Invocation {
                    machine: body.id,
                    parameters,
                },
                &mut associations,
            )?;
        }
    }
    if associations.calls.len() > 1 && !associations.calls.is_sorted() {
        associations.calls.sort_unstable();
    }
    associations.calls.dedup();
    invocations.require_associated_calls(&reached_machines, &associations.calls)?;
    let helper_key = |row: &AdmittedInstalledInterruptHelper| {
        (
            row.installation_machine(),
            row.installation(),
            row.callback_application(),
            row.machine(),
            row.operation(),
        )
    };
    if associations.helpers.len() > 1 && !associations.helpers.is_sorted_by_key(helper_key) {
        associations.helpers.sort_by_key(helper_key);
    }
    associations.helpers.dedup();
    Ok(associations.helpers)
}

fn check_closure<'a>(
    module: &'a TerminalModule,
    graph: &'a [DescriptorMachine],
    identities: &mut IdTable<MachineId, Option<ValueIdentityAnalysis<'a>>>,
    orders: &mut IdTable<MachineId, Option<ExecutionOrder<'a>>>,
    bodies: &IdTable<MachineId, Option<&'a TerminalMachine>>,
    invocations: &Calls<'a>,
    root: &Root<'_>,
    callback_application: u32,
    initial: Invocation,
    associations: &mut Associations,
) -> Result<(), String> {
    let mut pending = VecDeque::from([initial]);
    let mut visited = InvocationVisitedSet::default();
    while let Some(invocation) = pending.pop_front() {
        if !visited.insert(&invocation) {
            continue;
        }
        let body = bodies
            .get(invocation.machine)
            .and_then(|body| *body)
            .ok_or("arrival call body is missing")?;
        let identity = identities
            .get_mut(invocation.machine)
            .ok_or("arrival identity has no body slot")?;
        if identity.is_none() {
            *identity =
                Some(ValueIdentityAnalysis::new(module, graph, body.id).map_err(str::to_owned)?);
        }
        let identity = identity.as_mut().expect("prepared arrival identity");
        let order = orders
            .get_mut(invocation.machine)
            .ok_or("arrival execution order has no body slot")?;
        if order.is_none() {
            *order = Some(ExecutionOrder::new(body, invocations.get(body.id)?)?);
        }
        let order = order.as_ref().expect("prepared arrival execution order");
        let mut births = Vec::new();
        for operation in body.operations() {
            if operation_kind(module, &operation.kind)
                == Some(StaticInterruptOperation::BeginCompletion)
            {
                let actual = only_argument(&operation.kind)?;
                require_ack(
                    identity,
                    &invocation.parameters,
                    InvocationSite::Operation(operation.id),
                    actual,
                )?;
                if selected_body(module, body.id, operation.id, 0)? != root.completion {
                    return Err(format!(
                        "completion at {:?} selects another installation's controller",
                        operation.id
                    ));
                }
                births.push(operation.id);
            }
        }
        for operation in body.operations() {
            if let Some(kind) = operation_kind(module, &operation.kind) {
                let fail = |reason: &str| format!("arrival helper {:?}: {reason}", operation.id);
                if kind == StaticInterruptOperation::Install {
                    return Err(fail(
                        "a live handler cannot replace its installed interrupt table",
                    ));
                }
                let actual = only_argument(&operation.kind)?;
                match kind {
                    StaticInterruptOperation::Context => {
                        require_ack(
                            identity,
                            &invocation.parameters,
                            InvocationSite::Operation(operation.id),
                            actual,
                        )?;
                        let result = operation
                            .result
                            .as_structural()
                            .ok_or_else(|| fail("context view has no reference result"))?;
                        if !matches!(module.structural_type(result.structural_type).map(|row| &row.shape),
                            Some(StructuralTypeShape::Reference { referent, access: StructuralAccess::SharedBorrow })
                            if *referent == root.context)
                        {
                            return Err(fail(
                                "context view does not name this installation's retained context",
                            ));
                        }
                    }
                    StaticInterruptOperation::ArrivalFrame => {
                        require_ack(
                            identity,
                            &invocation.parameters,
                            InvocationSite::Operation(operation.id),
                            actual,
                        )?;
                        let result = operation
                            .result
                            .as_structural()
                            .ok_or_else(|| fail("arrival frame view has no reference result"))?;
                        if !is_shared_arrival_frame_reference(module, result.structural_type) {
                            return Err(fail(
                                "arrival frame view must return a shared borrow to [u64; 21]",
                            ));
                        }
                    }
                    StaticInterruptOperation::BeginCompletion => {}
                    StaticInterruptOperation::FinishCompletion => {
                        let begin = births.iter().copied().find(|begin| {
                            identity
                                .require(ValueIdentitySeed::Result(*begin), operation.id, actual)
                                .is_ok()
                        });
                        if let Some(begin) = begin {
                            require_completed_controller(
                                identity,
                                order,
                                &invocation.parameters,
                                root.completion,
                                Some(begin),
                                InvocationSite::Operation(operation.id),
                            )?;
                        } else {
                            let inherited =
                                invocation.parameters.iter().any(|&(ordinal, token)| {
                                    let Token::Permit { completed, .. } = token else {
                                        return false;
                                    };
                                    identity
                                        .require(
                                            ValueIdentitySeed::Parameter(ordinal),
                                            operation.id,
                                            actual,
                                        )
                                        .is_ok()
                                        && (completed
                                            || require_completed_controller(
                                                identity,
                                                order,
                                                &invocation.parameters,
                                                root.completion,
                                                None,
                                                InvocationSite::Operation(operation.id),
                                            )
                                            .is_ok())
                                });
                            if !inherited {
                                return Err(fail(
                                    "permit has no unchanged admitted begin and completed controller",
                                ));
                            }
                        }
                    }
                    StaticInterruptOperation::Install => unreachable!(),
                }
                associations
                    .helpers
                    .push(AdmittedInstalledInterruptHelper::issue(
                        provider_cohorts::issuer::PROVIDER_COHORT_ISSUER,
                        root.registration.machine,
                        root.registration.operation,
                        body.id,
                        callback_application,
                        operation.id,
                        kind,
                    ));
            }
        }
        for call in invocations.get(body.id)? {
            let mut parameters = Vec::new();
            if let Some(site) = call.site {
                for (ordinal, actual) in call.arguments.iter().enumerate() {
                    for &(source, token) in &invocation.parameters {
                        if identity
                            .require_at_invocation(
                                ValueIdentitySeed::Parameter(source),
                                site,
                                actual,
                            )
                            .is_ok()
                        {
                            let token = match token {
                                Token::Permit {
                                    machine,
                                    begin,
                                    completed,
                                } => Token::Permit {
                                    machine,
                                    begin,
                                    completed: completed
                                        || require_completed_controller(
                                            identity,
                                            order,
                                            &invocation.parameters,
                                            root.completion,
                                            None,
                                            site,
                                        )
                                        .is_ok(),
                                },
                                token => token,
                            };
                            parameters.push((ordinal, token));
                        }
                    }
                    for &begin in &births {
                        if identity
                            .require_at_invocation(ValueIdentitySeed::Result(begin), site, actual)
                            .is_ok()
                        {
                            parameters.push((
                                ordinal,
                                Token::Permit {
                                    machine: body.id,
                                    begin,
                                    completed: require_completed_controller(
                                        identity,
                                        order,
                                        &invocation.parameters,
                                        root.completion,
                                        Some(begin),
                                        site,
                                    )
                                    .is_ok(),
                                },
                            ));
                        }
                    }
                }
            }
            parameters.sort();
            parameters.dedup();
            if call.callees.is_empty() && !parameters.is_empty() {
                return Err(format!(
                    "arrival invocation {:?} in {:?} forwards a token without an exact selected body",
                    call.site,
                    body.declaration
                        .as_ref()
                        .and_then(|d| module.identities.text(d.machine.identity())),
                ));
            }
            for &callee in &call.callees {
                associations.calls.push((body.id, call.site, callee));
                pending.push_back(Invocation {
                    machine: callee,
                    parameters: parameters.clone(),
                });
            }
        }
    }
    Ok(())
}

fn require_ack(
    identity: &mut ValueIdentityAnalysis<'_>,
    parameters: &[(usize, Token)],
    operation: InvocationSite,
    actual: &StructuralArgument,
) -> Result<(), String> {
    if parameters.iter().any(|&(ordinal, token)| {
        token == Token::Acknowledgement
            && identity
                .require_at_invocation(ValueIdentitySeed::Parameter(ordinal), operation, actual)
                .is_ok()
    }) {
        Ok(())
    } else {
        Err(format!(
            "arrival helper {operation:?} does not receive this arrival's unchanged acknowledgement"
        ))
    }
}

fn is_shared_arrival_frame_reference(module: &TerminalModule, type_id: StructuralTypeId) -> bool {
    let Some(StructuralTypeShape::Reference {
        referent,
        access: StructuralAccess::SharedBorrow,
    }) = module.structural_type(type_id).map(|row| &row.shape)
    else {
        return false;
    };
    let Some(StructuralTypeShape::FixedArray {
        element,
        length: terminal_psi::ArrayExtent::Literal(21),
    }) = module.structural_type(*referent).map(|row| &row.shape)
    else {
        return false;
    };
    let Ok(expected_u64) = semantic_vocabulary::IntegerType::new(
        semantic_vocabulary::IntegerSign::Unsigned,
        64_u8.into(),
    ) else {
        return false;
    };
    matches!(
        module.structural_type(*element).map(|row| &row.shape),
        Some(StructuralTypeShape::PrimitiveScalar(
            semantic_vocabulary::ScalarType::Integer(actual)
        )) if *actual == expected_u64
    )
}

struct ExecutionOrder<'a> {
    positions: Vec<(InvocationSite, (semantic_vocabulary::BlockId, usize))>, // Sorted by `InvocationSite` for binary search; unique per machine body.
    dominance: terminal_semantics::control_graph::DominatorTree,
    call_ranges: IdTable<MachineId, Option<(usize, usize)>>, // Slice bounds into `calls` per callee `MachineId` for normal-returning calls.
    calls: Vec<(InvocationSite, &'a [StructuralArgument])>, // Grouped by callee `MachineId` and sorted by `InvocationSite`.
}

impl<'a> ExecutionOrder<'a> {
    fn new(body: &'a TerminalMachine, invocations: &[Call<'a>]) -> Result<Self, String> {
        let total_sites: usize = body
            .blocks
            .iter()
            .map(|block| block.operations.len() + 1)
            .sum();
        let mut positions: Vec<(InvocationSite, (semantic_vocabulary::BlockId, usize))> =
            Vec::with_capacity(total_sites);
        for block in &body.blocks {
            for (ordinal, operation) in block.operations.iter().enumerate() {
                positions.push((InvocationSite::Operation(operation.id), (block.id, ordinal)));
            }
            let site = match block.terminator {
                terminal_psi::Terminator::InvokeNoNormal { edge, .. } => {
                    Some(InvocationSite::InvokeNoNormal(edge))
                }
                terminal_psi::Terminator::ExternalCompletion { edge, .. } => {
                    Some(InvocationSite::ExternalCompletion(edge))
                }
                terminal_psi::Terminator::EliminateEmpty { .. }
                | terminal_psi::Terminator::Jump { .. }
                | terminal_psi::Terminator::Conditional { .. }
                | terminal_psi::Terminator::StructuralCase { .. }
                | terminal_psi::Terminator::Return { .. }
                | terminal_psi::Terminator::ReturnUnit { .. }
                | terminal_psi::Terminator::ReturnStructural { .. }
                | terminal_psi::Terminator::Crash { .. }
                | terminal_psi::Terminator::PrivilegeExit { .. } => None,
            };
            if let Some(site) = site {
                positions.push((site, (block.id, block.operations.len())));
            }
        }
        if positions.len() > 1 && !positions.is_sorted_by_key(|(site, _)| *site) {
            positions.sort_unstable_by_key(|(site, _)| *site);
        }
        if let Some(pair) = positions.windows(2).find(|pair| pair[0].0 == pair[1].0) {
            return Err(match pair[0].0 {
                InvocationSite::Operation(_) => {
                    "arrival execution order repeats an operation".into()
                }
                InvocationSite::InvokeNoNormal(_)
                | InvocationSite::ExternalCompletion(_)
                | InvocationSite::Cleanup { .. } => {
                    "arrival execution order repeats a terminal invocation".into()
                }
            });
        }
        let mut raw_calls = Vec::new();
        for call in invocations {
            if call.normal_return
                && let ([callee], Some(site)) = (call.callees.as_slice(), call.site)
            {
                raw_calls.push((*callee, site, call.arguments));
            }
        }
        if raw_calls.len() > 1 && !raw_calls.is_sorted_by_key(|(callee, site, _)| (*callee, *site))
        {
            raw_calls.sort_unstable_by_key(|(callee, site, _)| (*callee, *site));
        }
        let mut calls = Vec::with_capacity(raw_calls.len());
        let mut ranges: Vec<(MachineId, (usize, usize))> = Vec::new();
        for (callee, site, actuals) in raw_calls {
            let index = calls.len();
            calls.push((site, actuals));
            if let Some((_, (_, end))) = ranges
                .last_mut()
                .filter(|(previous, _)| *previous == callee)
            {
                *end = index + 1;
            } else {
                ranges.push((callee, (index, index + 1)));
            }
        }
        Ok(Self {
            positions,
            dominance: terminal_semantics::control_graph::dominators(body),
            call_ranges: flat_rows(ranges)?,
            calls,
        })
    }

    fn calls_for(&self, callee: MachineId) -> &[(InvocationSite, &'a [StructuralArgument])] {
        self.call_ranges
            .get(callee)
            .and_then(|range| *range)
            .map_or(&[], |(start, end)| &self.calls[start..end])
    }

    fn position(&self, site: InvocationSite) -> Option<(semantic_vocabulary::BlockId, usize)> {
        self.positions
            .binary_search_by_key(&site, |(existing, _)| *existing)
            .ok()
            .map(|entry_index| self.positions[entry_index].1)
    }

    fn precedes(&self, first: InvocationSite, second: InvocationSite) -> bool {
        let (Some((first_block, first_ordinal)), Some((second_block, second_ordinal))) =
            (self.position(first), self.position(second))
        else {
            return false;
        };
        if first_block == second_block {
            first_ordinal < second_ordinal
        } else {
            self.dominance.dominates(first_block, second_block)
        }
    }
}

fn require_completed_controller(
    identity: &mut ValueIdentityAnalysis<'_>,
    order: &ExecutionOrder<'_>,
    parameters: &[(usize, Token)],
    completion: MachineId,
    begin: Option<OperationId>,
    finish: InvocationSite,
) -> Result<(), String> {
    if order
        .calls_for(completion)
        .iter()
        .any(|&(operation, actuals)| {
            actuals.len() == 1
                && begin
                    .is_none_or(|begin| order.precedes(InvocationSite::Operation(begin), operation))
                && order.precedes(operation, finish)
                && require_ack(identity, parameters, operation, &actuals[0]).is_ok()
        })
    {
        Ok(())
    } else {
        Err(format!(
            "completion permit at {finish:?} has no normally completed selected controller call after {begin:?}"
        ))
    }
}

fn id_table_build_error(error: arena::IdTableBuildError) -> String {
    match error {
        arena::IdTableBuildError::RepeatedOrUnordered { .. } => {
            "arrival helper roster repeats an identity"
        }
        arena::IdTableBuildError::AllocationFailed => {
            "arrival helper identity span cannot be allocated"
        }
        arena::IdTableBuildError::SpanOverflow | arena::IdTableBuildError::SpanLimit { .. } => {
            "arrival helper identity span cannot be indexed"
        }
    }
    .to_owned()
}

fn flat_rows<Id: NumericId, T>(mut rows: Vec<(Id, T)>) -> Result<IdTable<Id, Option<T>>, String> {
    if rows.len() > 1 && !rows.is_sorted_by_key(|(identity, _)| *identity) {
        rows.sort_unstable_by_key(|(identity, _)| *identity);
    }
    IdTable::from_rows_with_gaps(
        rows.into_iter().map(|(id, row)| (id, Some(row))),
        usize::MAX,
    )
    .map_err(id_table_build_error)
}

fn membership<Id: NumericId>(identities: &[Id]) -> Result<IdTable<Id, Option<()>>, String> {
    let mut identities = identities.to_vec();
    if identities.len() > 1 && !identities.is_sorted() {
        identities.sort_unstable();
    }
    identities.dedup();
    IdTable::from_rows_with_gaps(
        identities.into_iter().map(|identity| (identity, Some(()))),
        usize::MAX,
    )
    .map_err(id_table_build_error)
}

fn operation_kind(
    module: &TerminalModule,
    kind: &OperationKind,
) -> Option<StaticInterruptOperation> {
    let OperationKind::BoundaryCall { boundary, .. } = kind else {
        return None;
    };
    module
        .boundary_machine(*boundary)?
        .declaration
        .as_ref()?
        .execution
        .static_interrupt_operation()
}

fn only_argument(kind: &OperationKind) -> Result<&StructuralArgument, String> {
    let [argument] = terminal_psi::call_structural_arguments(kind) else {
        return Err("arrival helper must retain its one token actual".into());
    };
    Ok(argument)
}

pub(super) fn selected_body(
    module: &TerminalModule,
    machine: MachineId,
    operation: OperationId,
    ordinal: u32,
) -> Result<MachineId, String> {
    let mut selections = module
        .interfaces
        .callback_applications
        .iter()
        .filter(|row| {
            row.registrar_machine == machine
                && row.registrar == operation
                && row.static_machine_ordinal == ordinal
        });
    let (Some(selection), None) = (selections.next(), selections.next()) else {
        return Err(format!(
            "operation {operation:?} has no unique selected helper at ordinal {ordinal}"
        ));
    };
    let mut bodies = module.machines.iter().filter(|body| {
        body.declaration.as_ref().is_some_and(|declaration| {
            declaration.same_identity_as(&module.identities, &selection.body, &module.identities)
        })
    });
    let (Some(body), None) = (bodies.next(), bodies.next()) else {
        return Err(format!(
            "operation {operation:?} selected helper has no unique checked body"
        ));
    };
    if !terminal_semantics::borrowed_storage::matches_helper_contract(module, selection, body) {
        return Err(format!(
            "operation {operation:?} changed the internal helper at ordinal {ordinal}"
        ));
    }
    Ok(body.id)
}

pub(super) fn acknowledgement_entry(
    module: &TerminalModule,
    registration: &TerminalInstalledInterruptRegistration,
    profile: target::TargetProfile,
    calling: &[calling_conventions::BoundaryCallingApplication],
) -> Result<u32, String> {
    let boundary = registration.registrar_boundary;
    let abi = module.calling_abi_identity(boundary)?;
    let mut candidates = calling.iter().filter(|row| {
        row.abi == abi
            && row.calling_owner_application.as_deref()
                == Some(registration.registrar_application.as_ref())
    });
    let (Some(registrar), None) = (candidates.next(), candidates.next()) else {
        return Err("installation lost its unique selected registrar Calling application".into());
    };
    if registrar.target != profile.native_target()
        || registrar.recomputed_commitment()? != registrar.commitment
    {
        return Err("installation registrar Calling application changed target or payload".into());
    }
    let telescope = calling_conventions::TerminalCallingTelescope::for_application(
        module, boundary, registrar,
    )?;
    let layouts = registrar
        .signature
        .callback_layouts
        .span(registrar.signature.callback_layout_rows)
        .ok_or("installation registrar has no complete callback layout roster")?;
    let mut selected = None;
    for callback in &registration.callbacks {
        let mut binders = telescope.binders.iter().filter(|binder| {
            binder.static_machine_ordinal == callback.static_machine_ordinal
                && *binder.requirement_identity == *callback.requirement
        });
        let (Some(binder), None) = (binders.next(), binders.next()) else {
            return Err("installed callback has no unique nominal registrar binder".into());
        };
        let mut materializations = registrar
            .plan
            .plan()
            .call
            .callback_materializations
            .iter()
            .filter(|row| row.binder == binder.binder);
        let (Some(materialization), None) = (materializations.next(), materializations.next())
        else {
            return Err("installed callback has no unique selected materialization".into());
        };
        if !matches!(
            materialization.destination,
            calling_conventions::NativePlace::Field { .. }
        ) {
            continue;
        }
        let mut destinations = layouts
            .iter()
            .filter(|layout| layout.destination == materialization.destination);
        let (Some(layout), None) = (destinations.next(), destinations.next()) else {
            return Err("installed callback has no unique selected destination layout".into());
        };
        let slot = crate::callback_destination_slot(module, profile, registrar, layout)?;
        if slot.application_commitment == registration.slot_commitment {
            if module
                .identities
                .text(registration.slot_declaration.identity())
                != Some(slot.declaration_identity.as_ref())
                || slot.application_encoding.as_ref() != registration.slot_encoding.as_slice()
            {
                return Err(
                    "installed acknowledgement slot changed its complete application".into(),
                );
            }
            if selected.replace(callback.application_index).is_some() {
                return Err("installation names more than one context recovery destination".into());
            }
        }
    }
    selected.ok_or_else(|| "installation has no context recovery destination".into())
}

struct Call<'a> {
    site: Option<InvocationSite>,
    callees: Vec<MachineId>,
    arguments: &'a [StructuralArgument],
    normal_return: bool,
}

struct Calls<'a> {
    bodies: IdTable<MachineId, Option<BodyCalls<'a>>>, // Direct, boundary, and affine-cleanup calls per reachable machine.
}

struct BodyCalls<'a> {
    calls: Vec<Call<'a>>,
    has_helpers: bool,
}

impl<'a> Calls<'a> {
    fn new(
        module: &'a TerminalModule,
        bodies: &IdTable<MachineId, Option<&'a TerminalMachine>>,
        graph: &SynchronousCallGraph<'a>,
        roots: impl IntoIterator<Item = MachineId>,
    ) -> Result<Self, String> {
        let mut pending: Vec<_> = roots.into_iter().collect();
        let mut prepared = bodies.map(|_, _| None);
        while let Some(machine) = pending.pop() {
            if prepared.get(machine).is_some_and(Option::is_some) {
                continue;
            }
            let body = bodies
                .get(machine)
                .copied()
                .flatten()
                .ok_or_else(|| format!("arrival invocation body {machine:?} is missing"))?;
            let mut calls = Vec::new();
            for block in &body.blocks {
                for invocation in block.module_invocations() {
                    let callee = bodies
                        .get(invocation.inputs.callee)
                        .copied()
                        .flatten()
                        .ok_or("arrival direct invocation has no exact body")?;
                    calls.push(Call {
                        site: Some(invocation.site),
                        callees: vec![callee.id],
                        arguments: invocation.inputs.structural_arguments,
                        normal_return: matches!(
                            invocation.site,
                            InvocationSite::Operation(_) | InvocationSite::Cleanup { .. }
                        ) && callee.result == TerminalMachineResult::Unit
                            && invocation.inputs.crash_continuations.is_empty(),
                    });
                }
                for operation in &block.operations {
                    let OperationKind::BoundaryCall {
                        boundary,
                        structural_arguments,
                        ..
                    } = &operation.kind
                    else {
                        continue;
                    };
                    if operation_kind(module, &operation.kind).is_some() {
                        continue;
                    }
                    let (callees, arguments, crash_free) = (
                        graph.boundary_callee(*boundary)?.into_iter().collect(),
                        structural_arguments.as_slice(),
                        module
                            .boundary_machine(*boundary)
                            .ok_or("arrival boundary invocation lost its declaration")?
                            .crash_routes
                            .is_empty(),
                    );
                    calls.push(Call {
                        site: Some(InvocationSite::Operation(operation.id)),
                        callees,
                        arguments,
                        normal_return: operation.result == OperationResult::Unit && crash_free,
                    });
                }
                if let Terminator::ExternalCompletion {
                    edge,
                    boundary,
                    structural_arguments,
                    ..
                } = &block.terminator
                {
                    calls.push(Call {
                        site: Some(InvocationSite::ExternalCompletion(*edge)),
                        callees: graph.boundary_callee(*boundary)?.into_iter().collect(),
                        arguments: structural_arguments,
                        normal_return: false,
                    });
                }
                for (_, actions) in block.terminator.cleanup_rosters() {
                    for action in actions {
                        if let TerminalAffineCleanupAction::InvokeOwned(cleanup) = action {
                            calls.push(Call {
                                site: None,
                                callees: vec![cleanup.cleanup_machine],
                                arguments: &[],
                                normal_return: false,
                            });
                        }
                    }
                }
            }
            for call in &calls {
                if call.site.is_some() {
                    for &callee in &call.callees {
                        let callee = bodies
                            .get(callee)
                            .copied()
                            .flatten()
                            .ok_or("arrival invocation lost its exact callee")?;
                        if callee.structural_parameters.len() != call.arguments.len()
                            || callee
                                .structural_parameters
                                .iter()
                                .zip(call.arguments)
                                .any(|(formal, actual)| formal.access != actual.access)
                        {
                            return Err(format!(
                                "arrival invocation {:?} changed its actual/formal roster",
                                call.site,
                            ));
                        }
                    }
                }
            }
            pending.extend(calls.iter().flat_map(|call| call.callees.iter()).copied());
            let has_helpers = body.operations().any(|operation| {
                operation_kind(module, &operation.kind)
                    .is_some_and(|kind| kind != StaticInterruptOperation::Install)
            });
            *prepared
                .get_mut(machine)
                .ok_or("arrival invocation has no body slot")? =
                Some(BodyCalls { calls, has_helpers });
        }
        Ok(Self { bodies: prepared })
    }

    fn get(&self, machine: MachineId) -> Result<&[Call<'a>], String> {
        self.bodies
            .get(machine)
            .and_then(Option::as_ref)
            .map(|body| body.calls.as_slice())
            .ok_or_else(|| format!("arrival invocation roster for {machine:?} is missing"))
    }

    fn reachable_from(
        &self,
        roots: impl IntoIterator<Item = MachineId>,
    ) -> Result<Vec<MachineId>, String> {
        let mut pending: Vec<_> = roots.into_iter().collect();
        let mut reached = self.bodies.map(|_, _| false);
        while let Some(machine) = pending.pop() {
            let seen = reached
                .get_mut(machine)
                .ok_or("arrival closure has no body slot")?;
            if !std::mem::replace(seen, true) {
                pending.extend(
                    self.get(machine)?
                        .iter()
                        .flat_map(|call| &call.callees)
                        .copied(),
                );
            }
        }
        Ok(reached
            .iter()
            .filter_map(|(machine, &seen)| seen.then_some(machine))
            .collect())
    }

    fn require_associated_calls(
        &self,
        reached: &IdTable<MachineId, Option<()>>,
        associated: &[(MachineId, Option<InvocationSite>, MachineId)],
    ) -> Result<(), String> {
        let mut reverse = self.bodies.map(|_, _| Vec::new());
        let mut helpers = self.bodies.map(|_, _| false);
        let mut pending = Vec::new();
        for (caller, body) in self.bodies.iter() {
            let Some(body) = body else {
                continue;
            };
            if body.has_helpers {
                pending.push(caller);
            }
            for call in &body.calls {
                for &callee in &call.callees {
                    reverse
                        .get_mut(callee)
                        .ok_or("arrival incoming call has no callee slot")?
                        .push(caller);
                }
            }
        }
        while let Some(callee) = pending.pop() {
            let seen = helpers
                .get_mut(callee)
                .ok_or("arrival helper has no body slot")?;
            if !std::mem::replace(seen, true) {
                let callers = reverse
                    .get(callee)
                    .ok_or("arrival reverse call has no body slot")?;
                pending.extend(callers.iter().copied());
            }
        }
        for (caller, body) in self.bodies.iter() {
            if !reached.get(caller).is_some_and(Option::is_some) {
                continue;
            }
            let Some(body) = body else {
                continue;
            };
            for call in &body.calls {
                for &callee in &call.callees {
                    if helpers.get(callee) == Some(&true)
                        && associated
                            .binary_search(&(caller, call.site, callee))
                            .is_err()
                    {
                        return Err(format!(
                            "arrival invocation {:?} from {caller:?} to {callee:?} has no registered token association",
                            call.site,
                        ));
                    }
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        BlockId, BoundaryMachineId, ContractId, EdgeId, IntegerSign, IntegerType, PlaceId,
        ScalarType, ServiceId, StructuralPlaceKind,
    };
    use terminal_psi::{
        ArrayExtent, Block, BoundaryDeclarationRole, BoundaryMachineDeclaration,
        BoundaryMachineResult, BoundaryParameterKind, CheckedBoundaryCallable,
        CheckedBoundaryExecution, CheckedMachineDeclaration, MachineContract,
        NominalDeclarationIdentity, Operation, OperationKind, OperationResult,
        RegisterTargetApplicability, StructuralMultiplicity, StructuralOperationResult,
        StructuralParameterDeclaration, StructuralPlaceDeclaration, StructuralRecordStorage,
        StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
        TerminalInstalledInterruptRegistration, TerminalMachine, TerminalMachineResult,
        TerminalModule, Terminator,
    };

    fn make_type(id: u64, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: StructuralTypeId::new(id).unwrap(),
            identity: TerminalIdentityIndex::ABSENT,
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
            requires: Vec::new(),
        }
    }

    fn run_arrival_frame_case(
        result_shape: StructuralTypeShape,
        pass_token: bool,
        with_ack_parameter: bool,
    ) -> Result<Vec<AdmittedInstalledInterruptHelper>, String> {
        let u64_ty = StructuralTypeId::new(1).unwrap();
        let ack_type = StructuralTypeId::new(3).unwrap();
        let context_type = StructuralTypeId::new(4).unwrap();
        let result_type = StructuralTypeId::new(5).unwrap();
        let u64_scalar =
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64_u8.into()).unwrap());

        let arrival_boundary = BoundaryMachineId::new(10).unwrap();
        let install_boundary = BoundaryMachineId::new(11).unwrap();
        let handler_id = MachineId::new(1).unwrap();
        let completion_id = MachineId::new(2).unwrap();
        let op_id = OperationId::new(1).unwrap();
        let forged_op_id = OperationId::new(99).unwrap();
        let block_id = BlockId::new(1).unwrap();
        let edge_id = EdgeId::new(1).unwrap();
        let ack_place = PlaceId::new(1).unwrap();
        let local_place = PlaceId::new(2).unwrap();
        let res_place = PlaceId::new(3).unwrap();

        let mut module = TerminalModule::declarations();
        module.types.structural_types = vec![
            make_type(1, StructuralTypeShape::PrimitiveScalar(u64_scalar)),
            make_type(
                2,
                StructuralTypeShape::FixedArray {
                    element: u64_ty,
                    length: ArrayExtent::Literal(21),
                },
            ),
            make_type(
                3,
                StructuralTypeShape::Record {
                    fields: Vec::new(),
                    storage: StructuralRecordStorage::Packed,
                },
            ),
            make_type(
                4,
                StructuralTypeShape::Record {
                    fields: Vec::new(),
                    storage: StructuralRecordStorage::Packed,
                },
            ),
            make_type(5, result_shape),
        ];

        let nominal = NominalDeclarationIdentity::new(TerminalIdentityIndex(1));
        module
            .interfaces
            .boundary_machines
            .push(BoundaryMachineDeclaration {
                id: arrival_boundary,
                declaration: Some(CheckedBoundaryCallable {
                    service_declaration: [0; 32],
                    source: CheckedMachineDeclaration {
                        crypto_round: None,
                        machine: nominal.clone(),
                        state: nominal.clone(),
                        semantic_declaration: TerminalIdentityIndex(1),
                        parameter_types: Vec::new(),
                        callable: TerminalIdentityIndex(1),
                        result_type: TerminalIdentityIndex(1),
                        contract: [0; 32],
                        published_may_suspend: false,
                        published_may_block: false,
                        specialization: None,
                    },
                    execution: CheckedBoundaryExecution::StaticInterruptArrivalFrame,
                    method_arguments: Vec::new(),
                    operational_dependencies: None,
                }),
                numeric_intrinsic: None,
                role: BoundaryDeclarationRole::Callable,
                kind: semantic_vocabulary::BoundaryRequirementKind::Machine,
                completion: semantic_vocabulary::BoundaryCompletion::NormalReturn,
                unconditional_termination: false,
                identity: TerminalIdentityIndex(1),
                owner: nominal.clone(),
                attachment: None,
                parameter_order: vec![BoundaryParameterKind::Structural],
                scalar_parameters: Vec::new(),
                scalar_secret_parameters: Vec::new(),
                crash_routes: Vec::new(),
                structural_parameters: vec![StructuralParameterDeclaration {
                    place: ack_place,
                    position: 0,
                    structural_type: ack_type,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    access: StructuralAccess::SharedBorrow,
                    qualifications: Vec::new().into(),
                    projected_qualifications: Vec::new().into(),
                    additional_input_qualifications: Vec::new().into(),
                }],
                result: BoundaryMachineResult::Structural(
                    terminal_psi::BoundaryStructuralResultDeclaration {
                        structural_type: result_type,
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        qualifications: Vec::new(),
                        projected_qualifications: Vec::new(),
                    },
                ),
                result_lifetimes: Some(vec![terminal_psi::DeclaredResultLifetime {
                    inputs: vec![terminal_psi::BoundaryLifetimeDependency::Referent {
                        argument_index: 0,
                        access: StructuralAccess::SharedBorrow,
                    }],
                    results: vec![Vec::new()],
                }]),
                requires: Vec::new(),
                normal_qualifications: Vec::new(),
                scalar_domain_requirements: Vec::new(),
                membership_requires: Vec::new(),
                membership_ensures: Vec::new(),
                scalar_requires: Vec::new(),
                scalar_ensures: Vec::new(),
                reference_outputs: Vec::new(),
                program_local_root_introductions: Vec::new(),
                content_guarantees: Vec::new(),
                fixed_service_reach: Vec::new(),
                service_reach_is_installation_bound: false,
                owning_service: None,
                published_service_ceiling: Vec::new(),
                published_synchronous_entries: Vec::new(),
            });

        let mut ops = Vec::new();
        let mut structural_places = vec![StructuralPlaceDeclaration {
            id: ack_place,
            kind: StructuralPlaceKind::Parameter { position: 0 },
        }];
        if !pass_token {
            structural_places.push(StructuralPlaceDeclaration {
                id: local_place,
                kind: StructuralPlaceKind::OperationResult {
                    producer: forged_op_id,
                    structural_type: ack_type,
                },
            });
            ops.push(Operation::unsuspended(
                forged_op_id,
                OperationResult::Structural(terminal_psi::SlabItem::new(
                    StructuralOperationResult {
                        place: local_place,
                        structural_type: ack_type,
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        qualifications: Vec::new().into(),
                        projected_qualifications: Vec::new().into(),
                        additional_input_qualifications: Vec::new().into(),
                        qualification_establishments: Vec::new().into(),
                        claims: Vec::new().into(),
                    },
                )),
                OperationKind::EstablishRecord { fields: Vec::new() },
            ));
        }
        structural_places.push(StructuralPlaceDeclaration {
            id: res_place,
            kind: StructuralPlaceKind::OperationResult {
                producer: op_id,
                structural_type: result_type,
            },
        });
        ops.push(Operation::unsuspended(
            op_id,
            OperationResult::Structural(terminal_psi::SlabItem::new(StructuralOperationResult {
                place: res_place,
                structural_type: result_type,
                multiplicity: StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
                qualification_establishments: Vec::new().into(),
                claims: Vec::new().into(),
            })),
            OperationKind::BoundaryCall {
                boundary: arrival_boundary,
                arguments: Vec::new().into(),
                structural_arguments: vec![StructuralArgument {
                    place: if pass_token { ack_place } else { local_place },
                    path: Vec::new().into(),
                    access: StructuralAccess::SharedBorrow,
                }]
                .into(),
                completion_receipts: Vec::new().into(),
                requirement_obligations: Vec::new().into(),
            },
        ));

        let mut block = Block::plain(
            block_id,
            Vec::new(),
            Terminator::ReturnUnit {
                edge: edge_id,
                cleanup_actions: Vec::new().into(),
            },
        );
        block.operations = ops.into();

        let mut handler = TerminalMachine {
            id: handler_id,
            assembly_target_requirement: RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            attachment: None,
            ranked_scc: None,
            structural_places: structural_places.into(),
            call_formations: Default::default(),
            block_entry_claims: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: block_id,
            blocks: vec![block].into(),
            contract: MachineContract::empty(ContractId::new(1).unwrap()),
        };
        handler.parameter_order = vec![BoundaryParameterKind::Structural];
        handler.structural_parameters = vec![StructuralParameterDeclaration {
            place: ack_place,
            position: 0,
            structural_type: ack_type,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::Owned,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        }];
        handler.result = TerminalMachineResult::Unit;

        module.machines.push(handler);

        let bodies = flat_rows(vec![(handler_id, module.machine(handler_id).unwrap())]).unwrap();
        let call_graph = SynchronousCallGraph::new(&module).unwrap();
        let invocations = Calls::new(&module, &bodies, &call_graph, [handler_id]).unwrap();
        let graph =
            descriptor_results::terminal_reference_graph_from(&module, vec![handler_id]).unwrap();
        let registration = TerminalInstalledInterruptRegistration {
            machine: MachineId::new(100).unwrap(),
            operation: OperationId::new(100).unwrap(),
            installer: install_boundary,
            service: ServiceId::new(1).unwrap(),
            registrar_boundary: install_boundary,
            registrar: nominal.clone(),
            registrar_owner: nominal.clone(),
            registrar_application: "".into(),
            registrar_declaring_application: "".into(),
            registrar_arguments: Vec::new(),
            registrar_lifetimes: Vec::new(),
            registrar_requirement: "".into(),
            slot_declaration: nominal,
            slot_commitment: [0; 32],
            slot_encoding: Vec::new(),
            callbacks: Vec::new(),
        };
        let root = Root {
            registration: &registration,
            context: context_type,
            completion: completion_id,
        };
        let mut identities = bodies.map(|_, _| None);
        let mut orders = bodies.map(|_, _| None);
        let mut associations = Associations::default();
        check_closure(
            &module,
            &graph,
            &mut identities,
            &mut orders,
            &bodies,
            &invocations,
            &root,
            0,
            Invocation {
                machine: handler_id,
                parameters: if with_ack_parameter {
                    vec![(0, Token::Acknowledgement)]
                } else {
                    Vec::new()
                },
            },
            &mut associations,
        )?;
        Ok(associations.helpers)
    }

    #[test]
    fn arrival_frame_helper_admits_valid_token_and_rejects_forged_token_or_wrong_return_type() {
        let arr21_ty = StructuralTypeId::new(2).unwrap();
        let u64_ty = StructuralTypeId::new(1).unwrap();

        // Positive: valid Token::Acknowledgement + shared borrow to [u64; 21].
        let helpers = run_arrival_frame_case(
            StructuralTypeShape::Reference {
                referent: arr21_ty,
                access: StructuralAccess::SharedBorrow,
            },
            true,
            true,
        )
        .expect("valid ArrivalFrame helper must be admitted");
        assert_eq!(helpers.len(), 1);
        assert_eq!(helpers[0].kind(), StaticInterruptOperation::ArrivalFrame);

        // Negative 1a: forged local token (same layout, not parameter 0).
        let err = run_arrival_frame_case(
            StructuralTypeShape::Reference {
                referent: arr21_ty,
                access: StructuralAccess::SharedBorrow,
            },
            false,
            true,
        )
        .expect_err("forged local acknowledgement token must be rejected");
        assert!(
            err.contains("unchanged acknowledgement"),
            "unexpected error: {err}"
        );

        // Negative 1b: unassociated entry (no Token::Acknowledgement).
        let err = run_arrival_frame_case(
            StructuralTypeShape::Reference {
                referent: arr21_ty,
                access: StructuralAccess::SharedBorrow,
            },
            true,
            false,
        )
        .expect_err("unassociated handler without Token::Acknowledgement must be rejected");
        assert!(
            err.contains("unchanged acknowledgement"),
            "unexpected error: {err}"
        );

        // Negative 2a: wrong return type (mutable borrow instead of shared borrow).
        let err = run_arrival_frame_case(
            StructuralTypeShape::Reference {
                referent: arr21_ty,
                access: StructuralAccess::MutableBorrow,
            },
            true,
            true,
        )
        .expect_err("mutable borrow return type must be rejected");
        assert!(err.contains("[u64; 21]"), "unexpected error: {err}");

        // Negative 2b: wrong referent type (@u64 instead of @[u64; 21]).
        let err = run_arrival_frame_case(
            StructuralTypeShape::Reference {
                referent: u64_ty,
                access: StructuralAccess::SharedBorrow,
            },
            true,
            true,
        )
        .expect_err("non-[u64; 21] referent must be rejected");
        assert!(err.contains("[u64; 21]"), "unexpected error: {err}");
    }

    #[test]
    fn invocation_visited_set_handles_growth_duplicates_and_distinct_tokens() {
        let mut set = InvocationVisitedSet::default();
        let mut expected = Vec::new();
        for i in 1u64..=80 {
            let machine = MachineId::new(i).unwrap();
            let ack = Invocation {
                machine,
                parameters: vec![(0, Token::Acknowledgement)],
            };
            let permit_open = Invocation {
                machine,
                parameters: vec![(
                    1,
                    Token::Permit {
                        machine,
                        begin: OperationId::new(i * 2).unwrap(),
                        completed: false,
                    },
                )],
            };
            let permit_done = Invocation {
                machine,
                parameters: vec![(
                    1,
                    Token::Permit {
                        machine,
                        begin: OperationId::new(i * 2).unwrap(),
                        completed: true,
                    },
                )],
            };
            for inv in [&ack, &permit_open, &permit_done] {
                assert!(set.insert(inv), "first insert must succeed");
                assert!(!set.insert(inv), "immediate duplicate must be rejected");
                expected.push(inv.clone());
            }
        }
        assert_eq!(set.entries.len(), expected.len());
        assert!(!set.buckets.is_empty());
        for inv in &expected {
            assert!(!set.insert(inv), "post-growth duplicate must be rejected");
        }
    }
}
