//! Propagate owned tokens along control edges. Bind symbolic input roots at
//! every call, including calls crossing a component installation.
use super::*;
use crate::module_analyses::MachineSlots;
use semantic_vocabulary::{CrashCause, PlaceId, StructuralTypeId, Termination};
use terminal_psi::{
    OperationKind, StructuralAccess, StructuralArgument, StructuralPathSegment,
    StructuralTypeShape, TargetMachineCallable as Target, TerminalMachine, Terminator,
};

type Resolver<'a> = &'a dyn Fn(BoundaryMachineId) -> Option<TokenCall>;

fn location(machine: &TerminalMachine) -> OperationId {
    machine.operations().next().map_or_else(
        || OperationId::new(1).expect("nonzero"),
        |operation| operation.id,
    )
}

fn owner(module: &TerminalModule, identity: StructuralTypeId) -> Option<&str> {
    module
        .identities
        .text(module.structural_type(identity)?.declaration_identity)
}

// These identities are issued by collect_toolchain_record_identities for
// admitted bundled Core declarations, independent of the local type spelling.
fn token_kinds(module: &TerminalModule, identity: StructuralTypeId) -> &'static [Kind] {
    match owner(module, identity) {
        Some("toolchain::Guard" | "toolchain::ReleaseSeal") => &[Kind::Guard],
        Some("toolchain::Obligation" | "toolchain::Completion" | "toolchain::FulfillmentSeal") => {
            &[Kind::Obligation]
        }
        Some("toolchain::ChannelSender" | "toolchain::CloseSeal") => &[Kind::ChannelSender],
        Some("toolchain::ChannelReceiver" | "toolchain::ReceiverCloseSeal") => {
            &[Kind::ChannelReceiver]
        }
        Some("toolchain::Channel") => &[Kind::ChannelSender, Kind::ChannelReceiver],
        Some("toolchain::Permit" | "toolchain::CapacitySeal") => &[Kind::Permit],
        Some("toolchain::InterruptMaskGuard") => &[Kind::InterruptMaskGuard],
        _ => &[],
    }
}

fn kind(module: &TerminalModule, identity: StructuralTypeId) -> Option<Kind> {
    token_kinds(module, identity).first().copied()
}

// A token inside an aggregate still crosses the boundary. Follow borrowed
// descriptors as well as owned fields when deciding whether a call leaks one.
fn carries_token(module: &TerminalModule, identity: StructuralTypeId) -> bool {
    let catalog = &module.types.structural_types;
    let mut pending = crate::slot_worklist::SlotWorklist::default();
    if !pending.enqueue_type(catalog, identity) {
        return true;
    }
    while let Some(slot) = pending.pop() {
        let row = &catalog[slot];
        if !token_kinds(module, row.id).is_empty() {
            return true;
        }
        if let StructuralTypeShape::FixedArray { element, .. }
        | StructuralTypeShape::ElementView { element, .. }
        | StructuralTypeShape::Reference {
            referent: element, ..
        } = row.shape
            && !pending.enqueue_type(catalog, element)
        {
            return true;
        }
        for field in row.shape.fields() {
            if let Some(child) = field.field_type.as_structural().or(field.inline_carrier)
                && !pending.enqueue_type(catalog, child)
            {
                return true;
            }
        }
    }
    false
}

// Only the exact bundled implementation can hide its internal park/retry
// loop behind a primitive wait. Wrappers always contribute their own effects.
fn core_operation(module: &TerminalModule, machine: &TerminalMachine) -> Option<&'static str> {
    use application_identity::type_identity::{
        encoding::{atom, byte_atom, compound},
        vocabulary::{Label, NameForm, OwnerForm},
    };
    let identity = module
        .identities
        .text(machine.declaration.as_ref()?.machine.identity())?;
    static OPERATIONS: std::sync::LazyLock<Vec<(&str, String)>> = std::sync::LazyLock::new(|| {
        [
            "acquire",
            "acquire_permit",
            "wait",
            "receive",
            "try_receive",
            "release",
            "release_permit",
            "fulfill",
            "close",
            "close_receiver",
            "oneshot",
            "channel",
            "send",
            "try_send",
        ]
        .into_iter()
        .map(|name| {
            let path = format!("concurrency/synchronization.omg::{name}");
            (
                name,
                compound(
                    NameForm::Nominal,
                    [
                        byte_atom(
                            OwnerForm::ToolchainSource,
                            &language_core::bundled_files::core_revision::SYNCHRONIZATION,
                        ),
                        atom(Label::Path, &path),
                    ],
                ),
            )
        })
        .collect()
    });
    OPERATIONS
        .iter()
        .find_map(|(name, owner)| (owner == identity).then_some(*name))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TaskBoundary {
    Start,
    TryStart,
    Finish,
    RequestCancel,
}

fn task_core_nominal(path: &str) -> String {
    use application_identity::type_identity::{
        encoding::{atom, byte_atom, compound},
        vocabulary::{Label, NameForm, OwnerForm},
    };
    compound(
        NameForm::Nominal,
        [
            byte_atom(
                OwnerForm::ToolchainSource,
                &language_core::bundled_files::core_revision::TASK,
            ),
            atom(Label::Path, path),
        ],
    )
}

fn is_task_type(module: &TerminalModule, identity: StructuralTypeId) -> bool {
    static TASK_TYPE: std::sync::LazyLock<String> =
        std::sync::LazyLock::new(|| task_core_nominal("concurrency/task.omg::Task"));
    owner(module, identity) == Some(TASK_TYPE.as_str())
}

fn task_boundary(
    module: &TerminalModule,
    boundary: &terminal_psi::BoundaryMachineDeclaration,
) -> Option<TaskBoundary> {
    static OWNERS: std::sync::LazyLock<(String, String)> = std::sync::LazyLock::new(|| {
        (
            task_core_nominal("TaskRuntime"),
            task_core_nominal("TaskLifecycle"),
        )
    });
    let service_id = boundary.owning_service?;
    let service = module.service(service_id)?;
    let schema = module
        .interfaces
        .service_schemas
        .iter()
        .find(|schema| schema.application == service.identity)?;
    let declaration = module.identities.text(schema.declaration)?;
    let identity = module.identities.text(boundary.identity)?;
    if declaration == OWNERS.0 {
        if identity == "TaskRuntime::start" || identity.starts_with("TaskRuntime::start#") {
            Some(TaskBoundary::Start)
        } else if identity == "TaskRuntime::try_start"
            || identity.starts_with("TaskRuntime::try_start#")
        {
            Some(TaskBoundary::TryStart)
        } else {
            None
        }
    } else if declaration == OWNERS.1 {
        if identity == "TaskLifecycle::finish" || identity.starts_with("TaskLifecycle::finish#") {
            Some(TaskBoundary::Finish)
        } else if identity == "TaskLifecycle::request_cancel"
            || identity.starts_with("TaskLifecycle::request_cancel#")
        {
            Some(TaskBoundary::RequestCancel)
        } else {
            None
        }
    } else {
        None
    }
}

fn task_worker(
    module: &TerminalModule,
    boundary: &terminal_psi::BoundaryMachineDeclaration,
) -> Option<MachineId> {
    let declaration = boundary.declaration.as_ref()?;
    declaration.method_arguments.iter().find_map(|argument| {
        if !matches!(argument, terminal_psi::ClosedReachArgument::Machine { .. }) {
            return None;
        }
        module
            .machines
            .iter()
            .find(|body| argument.checked_body(module, body.id).is_some())
            .map(|body| body.id)
    })
}

fn start_outcome_task_path(
    module: &TerminalModule,
    ty: StructuralTypeId,
) -> Option<(
    semantic_vocabulary::StructuralCaseId,
    semantic_vocabulary::StructuralFieldId,
)> {
    let StructuralTypeShape::Sum { cases } = &module.structural_type(ty)?.shape else {
        return None;
    };
    cases.iter().find_map(|case| {
        let name = module.identities.text(case.identity)?;
        if name != "Started" && !name.ends_with("::Started") {
            return None;
        }
        let [field] = case.fields.as_slice() else {
            return None;
        };
        Some((case.id, field.id))
    })
}

fn root(index: usize) -> PlacePath {
    PlacePath {
        root: Some(index),
        path: Vec::new(),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Occupancy {
    KnownEmpty,
    KnownFull,
    Unknown,
}

#[derive(Clone, Default, PartialEq, Eq)]
struct State {
    live: Vec<(PlaceId, Held)>,
    origins: Vec<(PlaceId, PlacePath)>,
    fields: Vec<(PlacePath, PlacePath)>,
    task_pools: Vec<(PlacePath, PlacePath)>,
    occupancy: Vec<(PlacePath, Occupancy)>,
}

impl State {
    fn push_tokens(&mut self, place: PlaceId, kinds: &[Kind], resource: &PlacePath) {
        for &kind in kinds {
            let entry = (
                place,
                Held {
                    kind,
                    resource: resource.clone(),
                },
            );
            if !self.live.contains(&entry) {
                self.live.push(entry);
            }
        }
    }

    fn set_occupancy(&mut self, path: PlacePath, next: Occupancy) {
        if !dag::must_equal(&path, &path) {
            return;
        }
        if let Some((_, prior)) = self.occupancy.iter_mut().find(|(key, _)| key == &path) {
            *prior = next;
        } else {
            self.occupancy.push((path, next));
        }
    }

    fn get_occupancy(&self, path: &PlacePath) -> Occupancy {
        if !dag::must_equal(path, path) {
            return Occupancy::Unknown;
        }
        self.occupancy
            .iter()
            .find_map(|(key, state)| (key == path).then_some(*state))
            .unwrap_or(Occupancy::Unknown)
    }

    fn degrade_occupancy_for(&mut self, path: &PlacePath) {
        for (slot, state) in &mut self.occupancy {
            if path.root.is_none() || slot.root == path.root {
                *state = Occupancy::Unknown;
            }
        }
    }

    fn bind_field(&mut self, path: PlacePath, origin: PlacePath) {
        self.fields.retain(|(key, _)| key != &path);
        self.fields.push((path, origin));
    }

    fn bind_task_pool(&mut self, task: PlacePath, pool: PlacePath) {
        self.task_pools.retain(|(key, _)| key != &task);
        self.task_pools.push((task, pool));
    }

    fn lookup_task_pool(&self, task: &PlacePath) -> Option<PlacePath> {
        self.task_pools
            .iter()
            .rev()
            .find_map(|(key, pool)| (key == task).then(|| pool.clone()))
    }

    fn resolve_field(&self, mut path: PlacePath) -> PlacePath {
        // Record initializers capture their inputs before the owned record moves.
        for (field, target) in self.fields.iter().rev() {
            if field.root == path.root && path.path.starts_with(&field.path) {
                let mut resolved = target.clone();
                resolved
                    .path
                    .extend_from_slice(&path.path[field.path.len()..]);
                path = resolved;
            }
        }
        path
    }

    fn bind(&mut self, place: PlaceId, origin: PlacePath) {
        self.origins.retain(|(previous, _)| *previous != place);
        self.origins.push((place, origin));
    }

    fn join(&mut self, other: &Self) -> bool {
        let mut changed = false;
        for (place, origin) in &other.origins {
            if let Some((_, prior)) = self.origins.iter_mut().find(|(id, _)| id == place) {
                if prior.root.is_some() && prior != origin {
                    *prior = unknown();
                    changed = true;
                }
            } else {
                self.origins.push((*place, origin.clone()));
                changed = true;
            }
        }
        for (field, _) in &other.fields {
            if !self.fields.iter().any(|(key, _)| key == field) {
                self.fields.push((field.clone(), unknown()));
                changed = true;
            }
        }
        for (field, prior) in &mut self.fields {
            if prior.root.is_some()
                && !other
                    .fields
                    .iter()
                    .any(|(key, value)| key == field && value == prior)
            {
                *prior = unknown();
                changed = true;
            }
        }
        for (task, _) in &other.task_pools {
            if !self.task_pools.iter().any(|(key, _)| key == task) {
                self.task_pools.push((task.clone(), unknown()));
                changed = true;
            }
        }
        for (task, prior) in &mut self.task_pools {
            if prior.root.is_some()
                && !other
                    .task_pools
                    .iter()
                    .any(|(key, value)| key == task && value == prior)
            {
                *prior = unknown();
                changed = true;
            }
        }
        for (slot, other_occ) in &other.occupancy {
            if let Some((_, prior)) = self.occupancy.iter_mut().find(|(key, _)| key == slot) {
                if *prior != *other_occ && *prior != Occupancy::Unknown {
                    *prior = Occupancy::Unknown;
                    changed = true;
                }
            } else {
                self.occupancy.push((slot.clone(), Occupancy::Unknown));
                changed = true;
            }
        }
        for (slot, prior) in &mut self.occupancy {
            if *prior != Occupancy::Unknown
                && !other
                    .occupancy
                    .iter()
                    .any(|(key, value)| key == slot && value == prior)
            {
                *prior = Occupancy::Unknown;
                changed = true;
            }
        }
        for token in &other.live {
            if !self.live.contains(token) {
                self.live.push(token.clone());
                changed = true;
            }
        }
        changed
    }

    fn consume(
        &mut self,
        module: &TerminalModule,
        machine: &TerminalMachine,
        argument: &StructuralArgument,
    ) {
        if argument.access != StructuralAccess::Owned {
            return;
        }
        if argument.path.is_empty() {
            self.live.retain(|(place, _)| *place != argument.place);
            return;
        }
        let moved_kinds = machine
            .structural_place_type(argument.place)
            .and_then(|root| {
                crate::runtime_structural_path_tip(
                    module.types.structural_types.iter(),
                    root,
                    &argument.path,
                )
            })
            .map_or(&[][..], |ty| token_kinds(module, ty.id));
        if !moved_kinds.is_empty() {
            self.live.retain(|(place, held)| {
                *place != argument.place || !moved_kinds.contains(&held.kind)
            });
        }
    }

    fn snapshot(&self, machine: MachineId, operation: OperationId, action: Action) -> Snapshot {
        Snapshot {
            machine,
            operation,
            action,
            live: self.live.iter().map(|(_, held)| held.clone()).collect(),
            spawned: false,
        }
    }
}

type CallbackProgram<'a> = (
    crate::callable_values::CallableValueProgram<'a>,
    Option<terminal_psi::execution::callable_reach::ReachableCallableInvocations>,
);

struct Analysis<'a> {
    slots: MachineSlots,
    module: &'a TerminalModule,
    entry: Option<MachineId>,
    resolve: Resolver<'a>,
    summaries: Vec<Option<TokenSummary>>,
    offsets: Vec<usize>,
    task_offset: usize,
    callable_values: std::cell::OnceCell<Option<CallbackProgram<'a>>>,
}

impl Analysis<'_> {
    fn task_completion_root(&self, worker: MachineId) -> Option<PlacePath> {
        self.slots
            .slot(worker)
            .map(|slot| root(self.task_offset + slot))
    }

    fn is_task_completion_root(&self, path: &PlacePath) -> bool {
        path.root.is_some_and(|index| index >= self.task_offset)
    }

    fn substitute_path(
        state: &State,
        summary_inputs: usize,
        actuals: &[PlacePath],
        imported: bool,
        resource: &PlacePath,
    ) -> PlacePath {
        let Some(index) = resource.root else {
            return unknown();
        };
        if index >= summary_inputs {
            return if imported {
                unknown()
            } else {
                resource.clone()
            };
        }
        let Some(actual) = actuals.get(index) else {
            return unknown();
        };
        let mut path = actual.clone();
        // Foreign field IDs are local to the producer. Widen a projected
        // argument to its caller root unless the path is portable.
        if !imported
            || resource.path.iter().all(|segment| {
                matches!(
                    segment,
                    terminal_psi::ResolvedStructuralPathSegment::FixedIndex(_)
                )
            })
        {
            path.path.extend_from_slice(&resource.path);
        }
        state.resolve_field(path)
    }

    fn resolve_capacity_target(
        &self,
        state: &State,
        caller_inputs: usize,
        mapped: PlacePath,
    ) -> PlacePath {
        if let Some(pool) = state.lookup_task_pool(&mapped) {
            pool
        } else if mapped.root.is_some_and(|index| index < caller_inputs) {
            mapped
        } else if self.is_task_completion_root(&mapped) {
            unknown()
        } else {
            mapped
        }
    }

    fn project(
        &self,
        machine: &TerminalMachine,
        state: &State,
        place: PlaceId,
        path: &[StructuralPathSegment],
    ) -> PlacePath {
        let mut origin = state
            .origins
            .iter()
            .find(|(source, _)| *source == place)
            .map_or_else(
                || {
                    root(
                        self.offsets[self.slots.slot(machine.id).expect("checked machine")]
                            + place.get() as usize,
                    )
                },
                |(_, resource)| resource.clone(),
            );
        if !path.is_empty() {
            let Some(identity) = machine.structural_place_type(place) else {
                return unknown();
            };
            // Both halves of a one-shot or channel borrow the same Slot.
            // Their field positions describe ownership, not separate resources.
            if matches!(
                owner(self.module, identity),
                Some("toolchain::Completion" | "toolchain::Channel")
            ) {
                return origin;
            }
            let Ok(segments) = crate::resolved_structural_path(
                self.module.types.structural_types.iter(),
                identity,
                path,
            ) else {
                return unknown();
            };
            for segment in segments {
                if segment == terminal_psi::ResolvedStructuralPathSegment::Referent {
                    if !state.origins.iter().any(|(source, _)| *source == place) {
                        return unknown();
                    }
                } else {
                    origin.path.push(segment);
                }
            }
        }
        state.resolve_field(origin)
    }

    fn arguments(
        &self,
        machine: &TerminalMachine,
        state: &State,
        arguments: &[StructuralArgument],
    ) -> Vec<PlacePath> {
        arguments
            .iter()
            .map(|argument| self.project(machine, state, argument.place, &argument.path))
            .collect()
    }

    fn callback(
        &self,
        machine: &TerminalMachine,
        operation: &terminal_psi::Operation,
    ) -> Option<MachineId> {
        let call = operation.kind.callable_invocation()?;
        let selection = machine.operations().find(|candidate| {
            candidate
                .result
                .as_scalar()
                .is_some_and(|value| value.id == call.callee)
        })?;
        let OperationKind::SelectMachine { descriptor } = selection.kind else {
            return None;
        };
        let selected = self.module.execution.callables.descriptor(descriptor)?;
        (selected.contract == call.contract).then_some(selected.machine)
    }

    fn callbacks(
        &self,
        machine: &TerminalMachine,
        operation: &terminal_psi::Operation,
    ) -> Option<Vec<MachineId>> {
        if let Some(callback) = self.callback(machine, operation) {
            return Some(vec![callback]);
        }
        let call = operation.kind.callable_invocation()?;
        let (program, reachable) = self
            .callable_values
            .get_or_init(|| {
                let implementations: Vec<_> = self
                    .module
                    .interfaces
                    .boundary_machines
                    .iter()
                    .filter_map(|boundary| {
                        let machine = match (self.resolve)(boundary.id) {
                            Some(TokenCall::Local(machine)) => machine,
                            Some(TokenCall::PendingProvider) => {
                                let bodies =
                                    crate::descriptor_results::selected_checked_provider_bodies(
                                        self.module,
                                        boundary,
                                    )?;
                                match bodies.as_slice() {
                                    [machine] => *machine,
                                    [] | [_, _, ..] => return None,
                                }
                            }
                            Some(TokenCall::Imported(_) | TokenCall::UnresolvedImport) | None => {
                                return None;
                            }
                        };
                        Some(crate::callable_values::CallableBoundaryImplementation {
                            boundary: boundary.id,
                            machine,
                        })
                    })
                    .collect();
                let program = if implementations.is_empty() {
                    crate::callable_values::terminal_callable_values(self.module).ok()?
                } else {
                    crate::callable_values::terminal_callable_values_with_boundary_implementations(
                        self.module,
                        &implementations,
                    )
                    .ok()?
                };
                let reachable = self.entry.and_then(|entry_id| {
                    crate::callable_values::reachable_callable_invocations(&program, [entry_id])
                        .ok()
                });
                Some((program, reachable))
            })
            .as_ref()?;
        let descriptors =
            program
                .closed_descriptors(machine.id, call.callee, call.contract)
                .or_else(|| {
                    // Interrupt registrations introduce roots outside the entry call graph.
                    if !self
                        .module
                        .interfaces
                        .installed_interrupt_registrations
                        .is_empty()
                    {
                        return None;
                    }
                    let summary = reachable.as_ref()?;
                    let reached = program
                        .checked_operation(summary, machine.id, operation.id)
                        .ok()??;
                    if !reached.targets_are_resolved() {
                        return None;
                    }
                    match &reached.target {
                    terminal_psi::execution::callable_reach::ReachedCallableTarget::Callable(
                        values,
                    ) => Some(values.descriptors.clone()),
                    terminal_psi::execution::callable_reach::ReachedCallableTarget::Declaration(_)
                    | terminal_psi::execution::callable_reach::ReachedCallableTarget::Opaque => {
                        None
                    }
                }
                })?;
        let mut machines = Vec::with_capacity(descriptors.len());
        for descriptor in descriptors {
            let selected = self.module.execution.callables.descriptor(descriptor)?;
            if selected.contract != call.contract {
                return None;
            }
            if !machines.contains(&selected.machine) {
                machines.push(selected.machine);
            }
        }
        (!machines.is_empty()).then_some(machines)
    }

    fn reaches_wait_wake(&self, reach: &[semantic_vocabulary::ServiceId]) -> bool {
        for service_id in reach {
            let Some(service) = self.module.service(*service_id) else {
                return true;
            };
            if self.module.is_core_wait_wake_service(service) {
                return true;
            }
            for parent in &service.parents {
                let Some(row) = self.module.service(*parent) else {
                    return true;
                };
                if self.module.is_core_wait_wake_service(row) {
                    return true;
                }
            }
        }
        false
    }

    fn pure_callback_contract(
        &self,
        contract_id: semantic_vocabulary::CallableContractId,
        caller_holds_tokens: bool,
    ) -> bool {
        let Some(contract) = self.module.execution.callables.contract(contract_id) else {
            return false;
        };
        let envelope = &contract.envelope;
        let proof = &contract.proof;
        let has_no_wait_wake = |reach: &[semantic_vocabulary::ServiceId]| {
            reach.iter().all(|service_id| {
                self.module.service(*service_id).is_some_and(|service| {
                    !self.module.is_core_wait_wake_service(service)
                        && service.parents.iter().all(|parent| {
                            self.module
                                .service(*parent)
                                .is_some_and(|row| !self.module.is_core_wait_wake_service(row))
                        })
                })
            })
        };
        let services_allowed = if caller_holds_tokens {
            envelope.service_reach.is_empty()
                && envelope.invocations.is_empty()
                && proof.published_service_ceiling.is_empty()
                && proof.published_synchronous_entries.is_empty()
                && proof.termination_premises.is_empty()
                && proof
                    .crash_routes
                    .iter()
                    .all(|route| route.cause != CrashCause::Trap)
        } else {
            has_no_wait_wake(&envelope.service_reach)
                && has_no_wait_wake(&proof.published_service_ceiling)
                && has_no_wait_wake(&proof.published_synchronous_entries)
        };
        // A pure callback contract guarantees termination, never blocks/suspends,
        // and neither accepts nor returns linear synchronization tokens. When the
        // caller holds live tokens, the contract must also reach or invoke no
        // services, carry no termination premises, and have no recoverable trap
        // crashes. When the caller holds no tokens, non-waiting services (never
        // `WaitWake`), trap crashes, and call-site-discharged termination
        // premises cannot affect caller token progress.
        !envelope.suspends
            && !envelope.blocks
            && !proof.published_may_suspend
            && !proof.published_may_block
            && matches!(
                envelope.termination,
                terminal_psi::TerminalCallableTermination::Terminates { .. }
            )
            && proof.termination == Termination::Terminates
            && services_allowed
            && contract
                .structural_parameters
                .iter()
                .all(|param| !carries_token(self.module, param.structural_type))
            && !matches!(
                &contract.proof_result,
                terminal_psi::TerminalMachineResult::Structural(result)
                    if carries_token(self.module, result.structural_type)
            )
    }

    fn body(&self, machine: &TerminalMachine) -> TokenSummary {
        let mut summary = TokenSummary {
            inputs: machine.structural_parameters.len(),
            ..Default::default()
        };
        if let Some(primitive) = core_operation(self.module, machine) {
            let payload_carries_token = machine
                .structural_parameters
                .iter()
                .skip(1)
                .any(|parameter| carries_token(self.module, parameter.structural_type));
            let action = match primitive {
                "acquire" => Action::Wait(WaitTarget::new(ResourceRole::Lock, root(0))),
                "acquire_permit" => Action::Wait(WaitTarget::new(ResourceRole::Permit, root(0))),
                "wait" => Action::Wait(WaitTarget::new(ResourceRole::Obligation, root(0))),
                "receive" => Action::Wait(WaitTarget::new(ResourceRole::ChannelSender, root(0))),
                "send" | "fulfill" | "try_send" if payload_carries_token => Action::Store,
                "send" => Action::Wait(WaitTarget::new(ResourceRole::ChannelReceiver, root(0))),
                _ => Action::Local,
            };
            summary
                .sites
                .push(State::default().snapshot(machine.id, location(machine), action));
            return summary;
        }
        let mut initial = State::default();
        for (index, input) in machine.structural_parameters.iter().enumerate() {
            let input_root = root(index);
            initial.bind(input.place, input_root.clone());
            let kinds = token_kinds(self.module, input.structural_type);
            if !kinds.is_empty() {
                initial.push_tokens(input.place, kinds, &input_root);
            }
        }
        if !initial.live.is_empty() {
            summary
                .sites
                .push(initial.snapshot(machine.id, location(machine), Action::Local));
        }
        let mut entries = vec![None; machine.blocks.len()];
        let entry = machine.block_slot(machine.entry).expect("checked entry");
        entries[entry] = Some(initial);
        let dominators = (machine.termination == Termination::NoGuarantee
            && machine.ranked_scc.is_none())
        .then(|| crate::control_graph::dominators(machine));
        let mut pending = vec![entry];
        while let Some(slot) = pending.pop() {
            let block = &machine.blocks[slot];
            let mut state = entries[slot].clone().expect("scheduled entry");
            let mut at = location(machine);
            for operation in &block.operations {
                at = operation.id;
                let result = operation.result.as_structural();
                let mut origin = None;
                if let Some(call) = operation.declared_invocation() {
                    let actuals = self.arguments(machine, &state, call.structural_arguments);
                    if let Target::Boundary(slot) = call.callee
                        && let Some(boundary) = self.module.boundary_machine(slot)
                        && let Some(result) = result
                        && let Some(arguments) = actuals.first()
                        && matches!(
                            boundary.declaration.as_ref().map(|decl| decl.execution),
                            Some(terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                                language_core::sealed_intrinsics::ActivationOperation::Prepare
                            ))
                        )
                        && let Ok(prepared) =
                            crate::calls::owned_activation::prepare_shape(self.module, boundary)
                    {
                        let mut key = self.project(machine, &state, result.place, &[]);
                        key.path
                            .push(terminal_psi::ResolvedStructuralPathSegment::Case(
                                prepared.ready,
                            ));
                        key.path
                            .push(terminal_psi::ResolvedStructuralPathSegment::Field(
                                prepared.owner,
                            ));
                        state.bind_field(key, arguments.clone());
                    }
                    let result_kinds = result.map_or(&[][..], |output| {
                        token_kinds(self.module, output.structural_type)
                    });
                    let result_kind = result_kinds.first().copied();
                    let input = call.structural_arguments.first().and_then(|arg| {
                        let root = machine.structural_place_type(arg.place)?;
                        let ty = crate::runtime_structural_path_tip(
                            self.module.types.structural_types.iter(),
                            root,
                            &arg.path,
                        )?;
                        let identity =
                            if let StructuralTypeShape::Reference { referent, .. } = ty.shape {
                                referent
                            } else {
                                ty.id
                            };
                        owner(self.module, identity)
                    });
                    let callee_core = match call.callee {
                        Target::Machine(callee) => self
                            .module
                            .machine(callee)
                            .and_then(|body| core_operation(self.module, body)),
                        Target::Boundary(_) => None,
                    };
                    let acquiring = matches!(
                        (input, result_kind),
                        (Some("toolchain::Lock"), Some(Kind::Guard))
                            | (Some("toolchain::PermitPool"), Some(Kind::Permit))
                    );
                    let payload_carries_token =
                        call.structural_arguments.iter().skip(1).any(|argument| {
                            machine
                                .structural_place_type(argument.place)
                                .is_some_and(|ty| carries_token(self.module, ty))
                        });
                    let first_actual = actuals.first().cloned().unwrap_or_else(unknown);
                    if let Some(primitive) = callee_core {
                        match primitive {
                            "channel" => {
                                state.set_occupancy(first_actual.clone(), Occupancy::KnownEmpty);
                            }
                            "send" => {
                                if payload_carries_token {
                                    summary.sites.push(state.snapshot(
                                        machine.id,
                                        at,
                                        Action::Store,
                                    ));
                                }
                                match state.get_occupancy(&first_actual) {
                                    Occupancy::KnownEmpty => {
                                        // Known available capacity: no wait edge, but `blocks?`
                                        // still forbids calling while `InterruptMaskGuard` is held.
                                        summary.sites.push(state.snapshot(
                                            machine.id,
                                            at,
                                            Action::Block,
                                        ));
                                        state.set_occupancy(
                                            first_actual.clone(),
                                            Occupancy::KnownFull,
                                        );
                                    }
                                    Occupancy::KnownFull | Occupancy::Unknown => {
                                        let mut wait_site = state.snapshot(
                                            machine.id,
                                            at,
                                            Action::Wait(WaitTarget::new(
                                                ResourceRole::ChannelReceiver,
                                                first_actual.clone(),
                                            )),
                                        );
                                        wait_site.record_paired_channel_slots();
                                        summary.sites.push(wait_site);
                                        state.degrade_occupancy_for(&first_actual);
                                    }
                                }
                            }
                            "receive" => match state.get_occupancy(&first_actual) {
                                Occupancy::KnownFull => {
                                    summary.sites.push(state.snapshot(
                                        machine.id,
                                        at,
                                        Action::Block,
                                    ));
                                    state
                                        .set_occupancy(first_actual.clone(), Occupancy::KnownEmpty);
                                }
                                Occupancy::KnownEmpty | Occupancy::Unknown => {
                                    let mut wait_site = state.snapshot(
                                        machine.id,
                                        at,
                                        Action::Wait(WaitTarget::new(
                                            ResourceRole::ChannelSender,
                                            first_actual.clone(),
                                        )),
                                    );
                                    wait_site.record_paired_channel_slots();
                                    summary.sites.push(wait_site);
                                    state.degrade_occupancy_for(&first_actual);
                                }
                            },
                            "try_send" => {
                                if payload_carries_token {
                                    summary.sites.push(state.snapshot(
                                        machine.id,
                                        at,
                                        Action::Store,
                                    ));
                                }
                                state.degrade_occupancy_for(&first_actual);
                            }
                            "try_receive" | "close" | "close_receiver" => {
                                state.degrade_occupancy_for(&first_actual);
                            }
                            "acquire" => {
                                summary.sites.push(state.snapshot(
                                    machine.id,
                                    at,
                                    Action::Wait(WaitTarget::new(
                                        ResourceRole::Lock,
                                        first_actual.clone(),
                                    )),
                                ));
                            }
                            "acquire_permit" => {
                                summary.sites.push(state.snapshot(
                                    machine.id,
                                    at,
                                    Action::Wait(WaitTarget::new(
                                        ResourceRole::Permit,
                                        first_actual.clone(),
                                    )),
                                ));
                            }
                            "wait" => {
                                summary.sites.push(state.snapshot(
                                    machine.id,
                                    at,
                                    Action::Wait(WaitTarget::new(
                                        ResourceRole::Obligation,
                                        first_actual.clone(),
                                    )),
                                ));
                            }
                            "fulfill" if payload_carries_token => {
                                summary
                                    .sites
                                    .push(state.snapshot(machine.id, at, Action::Store));
                            }
                            _ => {}
                        }
                    } else if let Target::Boundary(slot) = call.callee
                        && let Some(boundary) = self.module.boundary_machine(slot)
                        && let Some(kind) = task_boundary(self.module, boundary)
                    {
                        match kind {
                            TaskBoundary::Start | TaskBoundary::TryStart => {
                                if let Some(worker) = task_worker(self.module, boundary)
                                    && let Some(completion_root) = self.task_completion_root(worker)
                                {
                                    let pool_root =
                                        actuals.first().cloned().unwrap_or_else(unknown);
                                    let worker_actuals = actuals.get(1..).unwrap_or(&[]);
                                    self.spawn_task(
                                        &state,
                                        summary.inputs,
                                        &mut summary,
                                        state.snapshot(machine.id, at, Action::Local),
                                        worker,
                                        &completion_root,
                                        &pool_root,
                                        worker_actuals,
                                    );
                                    state.bind_task_pool(completion_root.clone(), pool_root);
                                    if kind == TaskBoundary::Start {
                                        origin = Some(completion_root);
                                    } else if let Some(result) = result
                                        && let Some((started_case, task_field)) =
                                            start_outcome_task_path(
                                                self.module,
                                                result.structural_type,
                                            )
                                    {
                                        let mut key =
                                            self.project(machine, &state, result.place, &[]);
                                        key.path.push(
                                            terminal_psi::ResolvedStructuralPathSegment::Case(
                                                started_case,
                                            ),
                                        );
                                        key.path.push(
                                            terminal_psi::ResolvedStructuralPathSegment::Field(
                                                task_field,
                                            ),
                                        );
                                        state.bind_field(key, completion_root);
                                    }
                                } else {
                                    summary.sites.push(state.snapshot(
                                        machine.id,
                                        at,
                                        Action::Unknown,
                                    ));
                                }
                                self.call(
                                    &state,
                                    &mut summary,
                                    state.snapshot(machine.id, at, Action::Local),
                                    call.callee,
                                    &actuals,
                                );
                            }
                            TaskBoundary::Finish => {
                                let task_origin = first_actual.clone();
                                let pool_origin =
                                    state.lookup_task_pool(&task_origin).unwrap_or_else(|| {
                                        if task_origin
                                            .root
                                            .is_some_and(|index| index < summary.inputs)
                                        {
                                            task_origin.clone()
                                        } else {
                                            unknown()
                                        }
                                    });
                                summary.sites.push(state.snapshot(
                                    machine.id,
                                    at,
                                    Action::Wait(WaitTarget::new(
                                        ResourceRole::TaskCompletion,
                                        task_origin,
                                    )),
                                ));
                                summary.sites.push(state.snapshot(
                                    machine.id,
                                    at,
                                    Action::Wait(WaitTarget::new(
                                        ResourceRole::WorkerCapacity,
                                        pool_origin,
                                    )),
                                ));
                                self.call(
                                    &state,
                                    &mut summary,
                                    state.snapshot(machine.id, at, Action::Local),
                                    call.callee,
                                    &actuals,
                                );
                            }
                            TaskBoundary::RequestCancel => {
                                self.call(
                                    &state,
                                    &mut summary,
                                    state.snapshot(machine.id, at, Action::Local),
                                    call.callee,
                                    &actuals,
                                );
                            }
                        }
                        for path in &actuals {
                            state.degrade_occupancy_for(path);
                        }
                    } else {
                        let first_owned = call
                            .structural_arguments
                            .first()
                            .is_some_and(|arg| arg.access == StructuralAccess::Owned);
                        let synthetic_wait_role = match (input, result_kind) {
                            (Some("toolchain::Lock"), Some(Kind::Guard)) => {
                                Some(ResourceRole::Lock)
                            }
                            (Some("toolchain::PermitPool"), Some(Kind::Permit)) => {
                                Some(ResourceRole::Permit)
                            }
                            (Some("toolchain::Await"), _) => Some(ResourceRole::Obligation),
                            (Some("toolchain::ChannelReceiver"), _) if !first_owned => {
                                Some(ResourceRole::ChannelSender)
                            }
                            _ => None,
                        };
                        if matches!(
                            input,
                            Some("toolchain::ChannelSender" | "toolchain::Obligation")
                        ) && payload_carries_token
                        {
                            summary
                                .sites
                                .push(state.snapshot(machine.id, at, Action::Store));
                        }
                        if let Some(role) = synthetic_wait_role {
                            let mut wait_site = state.snapshot(
                                machine.id,
                                at,
                                Action::Wait(WaitTarget::new(role, first_actual.clone())),
                            );
                            wait_site.record_paired_channel_slots();
                            summary.sites.push(wait_site);
                        }
                        self.call(
                            &state,
                            &mut summary,
                            state.snapshot(machine.id, at, Action::Local),
                            call.callee,
                            &actuals,
                        );
                        if let Target::Machine(callee_id) = call.callee
                            && let Some(callee_summary) = self
                                .slots
                                .slot(callee_id)
                                .and_then(|slot| self.summaries[slot].as_ref())
                            && let Some(returned) = &callee_summary.returned_origin
                        {
                            let mapped_origin = Self::substitute_path(
                                &state,
                                callee_summary.inputs,
                                &actuals,
                                false,
                                returned,
                            );
                            if let Some(returned_pool) = &callee_summary.returned_task_pool {
                                let mapped_pool = Self::substitute_path(
                                    &state,
                                    callee_summary.inputs,
                                    &actuals,
                                    false,
                                    returned_pool,
                                );
                                state.bind_task_pool(mapped_origin.clone(), mapped_pool);
                            }
                            origin = Some(mapped_origin);
                        }
                        // Passing either channel endpoint or its slot to any non-core
                        // callable (helper, callback, spawn, boundary) can mutate or
                        // share occupancy concurrently; degrade its local summary.
                        for path in &actuals {
                            state.degrade_occupancy_for(path);
                        }
                    }
                    for argument in call.structural_arguments {
                        state.consume(self.module, machine, argument);
                    }
                    if origin.is_none()
                        && (!result_kinds.is_empty()
                            || result.is_some_and(|output| {
                                is_task_type(self.module, output.structural_type)
                                    || matches!(
                                        self.module
                                            .structural_type(output.structural_type)
                                            .map(|ty| &ty.shape),
                                        Some(StructuralTypeShape::Reference { .. })
                                    )
                            }))
                    {
                        origin = Some(if acquiring || matches!(input, Some("toolchain::Slot")) {
                            first_actual
                        } else {
                            unknown()
                        });
                    }
                } else if let Some(call) = operation.kind.callable_invocation() {
                    let actuals = self.arguments(machine, &state, call.structural_arguments);
                    if let Some(callbacks) = self.callbacks(machine, operation) {
                        for callback in callbacks {
                            let first = summary.sites.len();
                            self.call(
                                &state,
                                &mut summary,
                                state.snapshot(machine.id, at, Action::Local),
                                Target::Machine(callback),
                                &actuals,
                            );
                            for site in &mut summary.sites[first..] {
                                if let Action::Wait(wait) = &site.action {
                                    site.action = Action::Callback(wait.clone());
                                }
                            }
                        }
                    } else if self.pure_callback_contract(call.contract, !state.live.is_empty())
                        && call.structural_arguments.iter().all(|argument| {
                            machine
                                .structural_place_type(argument.place)
                                .is_some_and(|ty| !carries_token(self.module, ty))
                        })
                    {
                        // Verified pure callback contract cannot wait, block, suspend,
                        // crash recoverably, or manipulate synchronization tokens.
                    } else {
                        summary
                            .sites
                            .push(state.snapshot(machine.id, at, Action::Unknown));
                    }
                    for path in &actuals {
                        state.degrade_occupancy_for(path);
                    }
                    for argument in call.structural_arguments {
                        state.consume(self.module, machine, argument);
                    }
                } else if let OperationKind::EstablishReference { source, .. }
                | OperationKind::MoveStructuralValue { source } = &operation.kind
                {
                    origin = Some(self.project(machine, &state, source.place, &source.path));
                    state.consume(self.module, machine, source);
                } else if let OperationKind::StructuralLeafCopy { source, path } = &operation.kind {
                    origin = Some(self.project(machine, &state, *source, path));
                } else if let OperationKind::MoveStructuralField { source, path, .. } =
                    &operation.kind
                {
                    origin = Some(self.project(machine, &state, *source, path));
                    if let Some(output) = result {
                        let moved_kinds = token_kinds(self.module, output.structural_type);
                        if !moved_kinds.is_empty() {
                            state.live.retain(|(place, held)| {
                                place != source || !moved_kinds.contains(&held.kind)
                            });
                        }
                    }
                } else if let OperationKind::DecomposeStructuralValue { subject } = &operation.kind
                {
                    state.consume(self.module, machine, subject);
                } else if let OperationKind::StoreStructuralField {
                    value,
                    destination,
                    path,
                    field,
                    ..
                } = &operation.kind
                {
                    if (state.live.iter().any(|(place, _)| *place == value.place)
                        || machine
                            .structural_place_type(value.place)
                            .is_some_and(|ty| carries_token(self.module, ty)))
                        && (machine.structural_parameter(*destination).is_some()
                            || path.contains(&StructuralPathSegment::Referent))
                    {
                        let escaped = self.project(machine, &state, value.place, &value.path);
                        state.degrade_occupancy_for(&escaped);
                        summary
                            .sites
                            .push(state.snapshot(machine.id, at, Action::Store));
                    } else if path.is_empty()
                        && field.is_none()
                        && value.access == StructuralAccess::Owned
                    {
                        // Initializing a local moves the debt from the temporary.
                        let resource = self.project(machine, &state, value.place, &value.path);
                        state.consume(self.module, machine, value);
                        state.bind(*destination, resource.clone());
                        if let Some(dest_type) = machine.structural_place_type(*destination) {
                            let dest_kinds = token_kinds(self.module, dest_type);
                            if !dest_kinds.is_empty() {
                                state.live.retain(|(place, _)| place != destination);
                                state.push_tokens(*destination, dest_kinds, &resource);
                            }
                        }
                    } else {
                        let stored = self.project(machine, &state, value.place, &value.path);
                        state.degrade_occupancy_for(&stored);
                    }
                } else if let OperationKind::EstablishRecord { fields } = &operation.kind
                    && let Some(record) = result
                {
                    for field in fields {
                        if let Some(argument) = field.value.as_structural() {
                            let mut key = self.project(machine, &state, record.place, &[]);
                            key.path
                                .push(terminal_psi::ResolvedStructuralPathSegment::Field(
                                    field.field,
                                ));
                            let value =
                                self.project(machine, &state, argument.place, &argument.path);
                            state.degrade_occupancy_for(&value);
                            state.bind_field(key, value);
                        }
                    }
                } else if matches!(operation.kind, OperationKind::TrappingInteger { .. }) {
                    summary
                        .sites
                        .push(state.snapshot(machine.id, at, Action::Crash));
                }
                if operation.suspension_crossing.is_some() {
                    summary
                        .sites
                        .push(state.snapshot(machine.id, at, Action::Suspend));
                }
                if let Some(result) = result {
                    if !matches!(operation.kind, OperationKind::EstablishStructuralLocal {}) {
                        let kinds = token_kinds(self.module, result.structural_type);
                        if !kinds.is_empty() {
                            let resource = origin.clone().unwrap_or_else(unknown);
                            state.push_tokens(result.place, kinds, &resource);
                            summary
                                .sites
                                .push(state.snapshot(machine.id, at, Action::Local));
                        }
                    }
                    if let Some(origin) = origin {
                        state.bind(result.place, origin);
                    }
                }
            }
            if let Some((_, call)) = block.terminator.declared_invocation() {
                self.call(
                    &state,
                    &mut summary,
                    state.snapshot(machine.id, at, Action::Local),
                    call.callee,
                    &self.arguments(machine, &state, call.structural_arguments),
                );
            }
            if let Terminator::Crash { cause, .. } = block.terminator {
                summary.sites.push(state.snapshot(
                    machine.id,
                    at,
                    match cause {
                        CrashCause::Trap => Action::Crash,
                        CrashCause::Abort => Action::Abort,
                    },
                ));
            }
            let cleanup =
                |summary: &mut TokenSummary,
                 actions: &[terminal_psi::TerminalAffineCleanupAction]| {
                    for action in actions {
                        if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(invocation) =
                            action
                        {
                            self.call(
                                &state,
                                summary,
                                state.snapshot(machine.id, at, Action::Local),
                                Target::Machine(invocation.cleanup_machine),
                                &self.arguments(
                                    machine,
                                    &state,
                                    std::slice::from_ref(&invocation.subject),
                                ),
                            );
                        }
                    }
                };
            if let Terminator::ReturnStructural { source, .. } = &block.terminator {
                let returned = self.project(machine, &state, *source, &[]);
                let returned_pool = state.lookup_task_pool(&returned);
                if self.is_task_completion_root(&returned) || returned_pool.is_some() {
                    match &mut summary.returned_origin {
                        Some(prior) if prior != &returned => *prior = unknown(),
                        Some(_) => {}
                        None => summary.returned_origin = Some(returned.clone()),
                    }
                    if let Some(pool) = returned_pool {
                        match &mut summary.returned_task_pool {
                            Some(prior) if prior != &pool => *prior = unknown(),
                            Some(_) => {}
                            None => summary.returned_task_pool = Some(pool),
                        }
                    } else if let Some(prior) = &mut summary.returned_task_pool {
                        *prior = unknown();
                    }
                }
            }
            if let Terminator::Return {
                cleanup_actions, ..
            }
            | Terminator::ReturnUnit {
                cleanup_actions, ..
            }
            | Terminator::ReturnStructural {
                cleanup_actions, ..
            } = &block.terminator
            {
                cleanup(&mut summary, cleanup_actions);
            }
            for edge in crate::control_graph::forwarded_bindings(block) {
                let target = edge.target;
                let arguments = edge.structural_arguments;
                cleanup(&mut summary, edge.cleanup_actions);
                let next = machine.block_slot(target).expect("checked successor");
                let mut outgoing = state.clone();
                for (argument, parameter) in arguments
                    .iter()
                    .zip(&machine.blocks[next].structural_parameters)
                {
                    let resource = self.project(machine, &state, argument.place, &argument.path);
                    outgoing.consume(self.module, machine, argument);
                    outgoing.bind(parameter.place, resource.clone());
                    let kinds = token_kinds(self.module, parameter.structural_type);
                    if !kinds.is_empty() {
                        outgoing.push_tokens(parameter.place, kinds, &resource);
                    }
                }
                if dominators
                    .as_ref()
                    .is_some_and(|tree| tree.dominates(target, block.id))
                {
                    summary
                        .sites
                        .push(outgoing.snapshot(machine.id, at, Action::BackEdge));
                }
                if let Some(prior) = &mut entries[next] {
                    if !prior.join(&outgoing) {
                        continue;
                    }
                } else {
                    entries[next] = Some(outgoing);
                }
                pending.push(next);
            }
        }
        summary
    }

    fn callees(&self, slot: BoundaryMachineId) -> Result<Vec<MachineId>, &'static str> {
        let boundary = self
            .module
            .boundary_machine(slot)
            .ok_or("missing synchronization boundary")?;
        if let Some(worker) = crate::calls::owned_activation::step_worker(self.module, boundary)? {
            return Ok(vec![worker]);
        }
        Ok(match (self.resolve)(slot) {
            Some(TokenCall::Local(machine)) => vec![machine],
            Some(TokenCall::PendingProvider) => {
                crate::descriptor_results::selected_checked_provider_bodies(self.module, boundary)
                    .unwrap_or_default()
            }
            None | Some(TokenCall::Imported(_) | TokenCall::UnresolvedImport) => Vec::new(),
        })
    }

    fn spawn_task(
        &self,
        state: &State,
        caller_inputs: usize,
        output: &mut TokenSummary,
        caller: Snapshot,
        worker: MachineId,
        completion_root: &PlacePath,
        pool_root: &PlacePath,
        worker_actuals: &[PlacePath],
    ) {
        let task_held = [
            Held {
                kind: Kind::TaskCompletion,
                resource: completion_root.clone(),
            },
            Held {
                kind: Kind::WorkerCapacity,
                resource: pool_root.clone(),
            },
        ];
        let Some(summary) = self
            .slots
            .slot(worker)
            .and_then(|slot| self.summaries[slot].as_ref())
        else {
            // Recursive spawn cycle (e.g., worker spawns itself directly or
            // mutually recursively). If the worker has no termination guarantee
            // or rank, record an unranked back-edge carrying its TaskCompletion
            // obligation so diverging recursive spawns fail closed.
            let action = match self.module.machine(worker) {
                Some(body)
                    if body.termination == Termination::Terminates || body.ranked_scc.is_some() =>
                {
                    Action::Ranked
                }
                Some(_) => Action::BackEdge,
                None => Action::Unknown,
            };
            output.sites.push(Snapshot {
                machine: caller.machine,
                operation: caller.operation,
                live: task_held.to_vec(),
                action,
                spawned: true,
            });
            return;
        };
        for site in &summary.sites {
            let mut nested = site.clone();
            nested.map_paths(|resource| {
                Self::substitute_path(state, summary.inputs, worker_actuals, false, resource)
            });
            if let Action::Wait(wait) | Action::Callback(wait) = &mut nested.action
                && wait.role == ResourceRole::WorkerCapacity
            {
                wait.target =
                    self.resolve_capacity_target(state, caller_inputs, wait.target.clone());
            }
            if !nested.spawned {
                for held in &task_held {
                    if !nested.live.contains(held) {
                        nested.live.push(held.clone());
                    }
                }
            }
            nested.spawned = true;
            nested.record_paired_channel_slots();
            if !output.sites.contains(&nested) {
                output.sites.push(nested);
            }
        }
        if !summary.handlers.is_empty() {
            output.handlers.push(unknown());
        }
    }

    fn call(
        &self,
        state: &State,
        output: &mut TokenSummary,
        caller: Snapshot,
        target: Target,
        actuals: &[PlacePath],
    ) {
        self.call_inner(state, output, caller, target, actuals, false);
    }

    fn call_inner(
        &self,
        state: &State,
        output: &mut TokenSummary,
        mut caller: Snapshot,
        target: Target,
        actuals: &[PlacePath],
        separate_activation: bool,
    ) {
        let selection = match target {
            Target::Machine(machine) => Some(TokenCall::Local(machine)),
            Target::Boundary(slot) => (self.resolve)(slot),
        };
        let imported = matches!(selection, Some(TokenCall::Imported(_)));
        let summary = match &selection {
            Some(TokenCall::Imported(summary)) => summary.as_ref(),
            Some(TokenCall::Local(machine)) => {
                let Some(summary) = self
                    .slots
                    .slot(*machine)
                    .and_then(|slot| self.summaries[slot].as_ref())
                else {
                    caller.action = match self.module.machine(*machine) {
                        Some(body)
                            if body.termination == Termination::Terminates
                                || body.ranked_scc.is_some() =>
                        {
                            Action::Ranked
                        }
                        Some(_) => Action::BackEdge,
                        None => Action::Unknown,
                    };
                    output.sites.push(caller);
                    return;
                };
                summary
            }
            Some(TokenCall::UnresolvedImport) => {
                caller.action = Action::MissingImport;
                output.sites.push(caller);
                return;
            }
            Some(TokenCall::PendingProvider) | None => {
                let Target::Boundary(slot) = target else {
                    unreachable!()
                };
                let Some(boundary) = self.module.boundary_machine(slot) else {
                    caller.action = Action::MissingImport;
                    output.sites.push(caller);
                    return;
                };
                let mut record = |action| {
                    output.sites.push(Snapshot {
                        action,
                        ..caller.clone()
                    })
                };
                let is_internal_park = matches!(
                    boundary.declaration.as_ref().map(|decl| decl.execution),
                    Some(terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                        language_core::sealed_intrinsics::ActivationOperation::Park
                            | language_core::sealed_intrinsics::ActivationOperation::ParkShared
                            | language_core::sealed_intrinsics::ActivationOperation::ParkMutable
                    ))
                );
                let is_step_worker = matches!(
                    boundary.declaration.as_ref().map(|decl| decl.execution),
                    Some(terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                        language_core::sealed_intrinsics::ActivationOperation::StepFixed
                            | language_core::sealed_intrinsics::ActivationOperation::StepFixedProgress
                            | language_core::sealed_intrinsics::ActivationOperation::StepSplit
                            | language_core::sealed_intrinsics::ActivationOperation::StepSplitProgress
                    ))
                );
                if let Some(declaration) = &boundary.declaration {
                    if declaration.source.published_may_block {
                        let reaches_wait_wake = self
                            .reaches_wait_wake(&boundary.fixed_service_reach)
                            || self.reaches_wait_wake(&boundary.published_service_ceiling)
                            || boundary
                                .owning_service
                                .is_some_and(|service_id| self.reaches_wait_wake(&[service_id]));
                        if reaches_wait_wake {
                            record(Action::InternalWaitWake);
                        } else {
                            record(Action::Block);
                        }
                    }
                    if is_internal_park {
                        record(Action::InternalPark);
                    } else if declaration.source.published_may_suspend {
                        record(Action::Suspend);
                    }
                }
                if boundary
                    .crash_routes
                    .iter()
                    .any(|route| route.cause == CrashCause::Trap)
                {
                    record(Action::Crash);
                }
                // The selected body contributes its waits in addition to the
                // boundary's declared blocking, suspension and crash effects.
                let Ok(bodies) = self.callees(slot) else {
                    record(Action::Unknown);
                    return;
                };
                if !bodies.is_empty() {
                    for body in bodies {
                        self.call_inner(
                            state,
                            output,
                            caller.clone(),
                            Target::Machine(body),
                            actuals,
                            is_step_worker,
                        );
                    }
                    return;
                }
                if selection.is_none()
                    && task_boundary(self.module, boundary).is_none()
                    && boundary.structural_parameters.iter().any(|input| {
                        carries_token(self.module, input.structural_type)
                            && !(kind(self.module, input.structural_type)
                                == Some(Kind::InterruptMaskGuard)
                                && boundary.declaration.as_ref().is_some_and(|declaration| {
                                    declaration.execution
                                        == terminal_psi::CheckedBoundaryExecution::Provider
                                }))
                    })
                {
                    record(Action::Foreign);
                }
                if !boundary.published_synchronous_entries.is_empty() && !caller.live.is_empty() {
                    record(Action::Unknown);
                }
                return;
            }
        };
        for site in &summary.sites {
            let mut nested = site.clone();
            nested.map_paths(|resource| {
                Self::substitute_path(state, summary.inputs, actuals, imported, resource)
            });
            if let Action::Wait(wait) | Action::Callback(wait) = &mut nested.action
                && wait.role == ResourceRole::WorkerCapacity
            {
                wait.target =
                    self.resolve_capacity_target(state, output.inputs, wait.target.clone());
            }
            if imported {
                nested.machine = caller.machine;
                nested.operation = caller.operation;
            }
            // A stepped worker parks its own activation and returns `Parked`
            // synchronously to the scheduler; the scheduler's held tokens stay
            // on the scheduler's stack and do not cross the worker's park.
            // Spawned tasks execute in independent concurrent activations and
            // never inherit the spawner's held stack tokens either.
            let merge_caller_tokens =
                !nested.spawned && !(separate_activation && nested.action == Action::InternalPark);
            if merge_caller_tokens {
                for held in &caller.live {
                    if !nested.live.contains(held) {
                        nested.live.push(held.clone());
                    }
                }
            }
            nested.record_paired_channel_slots();
            if !output.sites.contains(&nested) {
                output.sites.push(nested);
            }
        }
        if !summary.handlers.is_empty() {
            output.handlers.push(unknown());
        }
    }

    fn append_root(&mut self, machine: &TerminalMachine, result: &mut TokenSummary, handler: bool) {
        self.build(machine.id);
        let slot = self.slots.slot(machine.id).expect("checked registration");
        let summary = self.summaries[slot].as_ref().expect("built registration");
        for site in &summary.sites {
            let mut snapshot = site.clone();
            snapshot.record_paired_channel_slots();
            snapshot.map_paths(|path| {
                if path.root.is_some_and(|root| root < summary.inputs) {
                    unknown()
                } else {
                    path.clone()
                }
            });
            if handler && let Action::Wait(wait) | Action::Callback(wait) = &snapshot.action {
                result.handlers.push(wait.target.clone());
            }
            result.sites.push(snapshot);
        }
    }

    fn build(&mut self, entry: MachineId) {
        let mut active = vec![false; self.module.machines.len()];
        let mut pending = vec![(entry, false)];
        while let Some((identity, finish)) = pending.pop() {
            // Missing callees produce Unknown at the exact calling site.
            let Some(index) = self.slots.slot(identity) else {
                continue;
            };
            let machine = &self.module.machines[index];
            if self.summaries[index].is_some() {
                continue;
            }
            if finish {
                self.summaries[index] = Some(self.body(machine));
                active[index] = false;
            } else if !active[index] {
                active[index] = true;
                pending.push((identity, true));
                pending.extend(
                    machine
                        .module_invocations()
                        .map(|call| (call.inputs.callee, false)),
                );
                pending.extend(
                    machine
                        .operations()
                        .filter_map(|operation| self.callbacks(machine, operation))
                        .flatten()
                        .map(|callee| (callee, false)),
                );
                for call in machine.boundary_invocations() {
                    if let Some(boundary) = self.module.boundary_machine(call.boundary)
                        && matches!(
                            task_boundary(self.module, boundary),
                            Some(TaskBoundary::Start | TaskBoundary::TryStart)
                        )
                        && let Some(worker) = task_worker(self.module, boundary)
                    {
                        pending.push((worker, false));
                    }
                    // Failed resolution is reported at the exact site in call().
                    if let Ok(bodies) = self.callees(call.boundary) {
                        pending.extend(bodies.into_iter().map(|callee| (callee, false)));
                    }
                }
            }
        }
    }
}

pub(super) fn collect(
    module: &TerminalModule,
    entry: Option<MachineId>,
    resolve: Resolver<'_>,
    exporting: bool,
) -> TokenSummary {
    let mut result = TokenSummary::default();
    let has_tokens = module
        .types
        .structural_types
        .iter()
        .any(|ty| kind(module, ty.id).is_some());
    if !has_tokens
        && !exporting
        && module.interfaces.boundary_machines.is_empty()
        && module
            .interfaces
            .installed_interrupt_registrations
            .is_empty()
    {
        return result;
    }
    let mut offset = module
        .machines
        .iter()
        .map(|machine| machine.structural_parameters.len())
        .max()
        .unwrap_or(0);
    let offsets = module
        .machines
        .iter()
        .map(|machine| {
            let first = offset;
            offset += machine
                .structural_places
                .iter()
                .map(|place| place.id.get() as usize)
                .max()
                .unwrap_or(0)
                + 1;
            first
        })
        .collect();
    let task_offset = offset;
    let Ok(slots) = MachineSlots::new(module) else {
        if let Some(machine) = module.machines.first() {
            result.sites.push(State::default().snapshot(
                machine.id,
                location(machine),
                Action::Unknown,
            ));
        }
        return result;
    };
    let mut analysis = Analysis {
        slots,
        module,
        entry,
        resolve,
        summaries: vec![None; module.machines.len()],
        offsets,
        task_offset,
        callable_values: std::cell::OnceCell::new(),
    };
    if let Some(entry) = entry {
        analysis.build(entry);
        if let Some(summary) = analysis
            .slots
            .slot(entry)
            .and_then(|slot| analysis.summaries[slot].as_ref())
        {
            result = summary.clone();
        } else {
            result.sites.push(State::default().snapshot(
                entry,
                OperationId::new(1).expect("nonzero"),
                Action::Unknown,
            ));
        }
    }
    for registration in &module.interfaces.installed_interrupt_registrations {
        let unresolved = || {
            State::default().snapshot(
                registration.machine,
                registration.operation,
                Action::Unknown,
            )
        };
        let Some(installer) = module
            .boundary_machine(registration.installer)
            .and_then(|boundary| boundary.declaration.as_ref())
        else {
            result.sites.push(unresolved());
            continue;
        };
        // An installation can be the only root. Bind all of its selected work
        // and callbacks, including when the module has no executable entry.
        for argument in &installer.method_arguments {
            if matches!(argument, terminal_psi::ClosedReachArgument::Machine { .. }) {
                if let Some(machine) = module
                    .machines
                    .iter()
                    .find(|body| argument.checked_body(module, body.id).is_some())
                {
                    analysis.append_root(machine, &mut result, false);
                } else {
                    result.sites.push(unresolved());
                }
            }
        }
        for callback in &registration.callbacks {
            if let Some(handler) = module
                .machines
                .iter()
                .find(|machine| machine.declaration.as_ref() == Some(&callback.body))
            {
                analysis.append_root(handler, &mut result, true);
            } else {
                result.sites.push(unresolved());
            }
        }
    }
    if !exporting {
        for site in &mut result.sites {
            if let Action::Wait(wait) | Action::Callback(wait) = &mut site.action
                && wait.role == ResourceRole::WorkerCapacity
                && analysis.is_task_completion_root(&wait.target)
            {
                wait.target = unknown();
            }
        }
    }
    result
}
