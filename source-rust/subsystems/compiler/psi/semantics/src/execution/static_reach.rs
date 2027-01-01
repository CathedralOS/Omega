// Static service-reach and operational-effect derivation over checked calls
// and exact callback substitutions.
//
// Each machine's `StaticReachSummary` tracks concrete `ServiceId`s plus open
// callback-parameter projections (`StaticReachTerm`) alongside five boolean
// operational axes (`[may_suspend, may_block, may_trap, may_abort, may_diverge]`,
// each as a `StaticOperationalTerm`). `derive` validates strict ordering of
// machines, static parameters, and call-site applications, builds a flat CSR
// caller graph (`pred_offsets` / `pred_callers`), and runs a worklist fixed
// point that substitutes concrete callback actuals into callee summaries.
//
// We run propagation in two passes: first from body-derived contributions
// alone so wrappers that forward a callback binder retain their symbolic binder
// dependency, then a second pass seeded with machines that authored a
// conservative ceiling (`suspends`, `blocks`, `crashes Cause`) without any
// binder dependency so those ceilings publish `true` and propagate to callers.
// `template_commitment` hashes the normalized portable interface (service
// identities, invocations, projections, operational terms, and write-frame
// dependencies) without allocation-local machine IDs.

// This module derives and substitutes static reach over already-lowered calls
// and static callback bindings. It does not check callback contract refinement
// (the caller verifies refinement separately) or resolve dynamic runtime
// `CallMachine` targets (those live in `callable_values`).

use crate::body_services::union_sorted_services;
use semantic_vocabulary::{CrashCause, InvocationSite, MachineId, ServiceId, Termination};
use std::fmt;
use terminal_psi::static_reach::{
    StaticOperationalTerm, StaticReachApplication, StaticReachArgument, StaticReachParameter,
    StaticReachSummary, StaticReachTerm,
};
use terminal_psi::{
    ContractDependency, OperationKind, TerminalCallableTermination, TerminalModule, Terminator,
    UnoptimizedBehaviorOperation, UnoptimizedMachineBehavior,
};

type Result<T> = std::result::Result<T, &'static str>;

/// A failed derivation retains the invocation that exposed a missing callback
/// binding. Other derivation failures keep their existing static reason.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DerivationError {
    pub reason: &'static str,
    pub call: Option<CallContext>, // Populated when an abstract callback call lost its originating parameter.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallContext {
    pub caller: MachineId,
    pub site: InvocationSite,
    pub callee: MachineId,
    pub binding: Option<u32>, // Static parameter slot recorded on the lowered invocation, if any.
    /// Actual rows naming this caller or this required callback.
    pub parameters: Vec<StaticReachParameter>,
}

impl From<&'static str> for DerivationError {
    fn from(reason: &'static str) -> Self {
        Self { reason, call: None }
    }
}

impl fmt::Display for CallContext {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "caller={:?}, site={:?}, callee={:?}, static_reach_binding={:?}, parameter rows={:?}",
            self.caller,
            self.site,
            self.callee,
            self.binding,
            &self.parameters[..self.parameters.len().min(8)],
        )?;
        if self.parameters.len() > 8 {
            write!(
                formatter,
                " ({} further rows omitted)",
                self.parameters.len() - 8
            )?;
        }
        Ok(())
    }
}

impl fmt::Display for DerivationError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(self.reason)?;
        if let Some(call) = &self.call {
            write!(formatter, "; {call}")?;
        }
        Ok(())
    }
}

impl std::error::Error for DerivationError {}

enum Contribution<'a> {
    Fixed {
        reach: Vec<ServiceId>,
        /// `[may_suspend, may_block, may_trap, may_abort, may_diverge]`
        operational: [bool; 5],
    },
    Call {
        callee: usize,
        arguments: &'a [StaticReachArgument],
        reach_only: bool,
    },
    OperationalCall {
        callee: usize,
    },
}

pub fn crash_flags(routes: &[terminal_psi::CrashRouteBucket]) -> [bool; 2] {
    [
        routes.iter().any(|route| route.cause == CrashCause::Trap),
        routes.iter().any(|route| route.cause == CrashCause::Abort),
    ]
}

pub fn direct_machine_crashes(machine: &terminal_psi::TerminalMachine) -> [bool; 2] {
    direct_machine_crashes_body(
        crate::module_analyses::body_cursor::MachineBodyRef::from_blocks(&machine.blocks),
    )
}

pub(crate) fn direct_machine_crashes_body(
    body: crate::module_analyses::body_cursor::MachineBodyRef<'_>,
) -> [bool; 2] {
    let mut flags = [false; 2];
    for block_slot in 0..body.len() {
        for op_index in 0..body.block_op_count(block_slot) {
            if let Some((_, row)) = body.slab_op_row(block_slot, op_index) {
                if row.op_tag() == Some(terminal_psi::machines::body_slab::OpTag::TrappingInteger) {
                    flags[0] = true;
                }
            } else if matches!(
                body.op_at(block_slot, op_index).kind,
                OperationKind::TrappingInteger { .. }
            ) {
                flags[0] = true;
            }
        }
        if let Some((slab, term_row)) = body.slab_term_row(block_slot) {
            if term_row.term_tag() == Some(terminal_psi::machines::body_slab::TermTag::Crash)
                && let Terminator::Crash { cause, .. } = term_row.decode_terminator(slab)
            {
                match cause {
                    CrashCause::Trap => flags[0] = true,
                    CrashCause::Abort => flags[1] = true,
                }
            }
        } else if let Terminator::Crash { cause, .. } = &*body.terminator_at(block_slot) {
            match cause {
                CrashCause::Trap => flags[0] = true,
                CrashCause::Abort => flags[1] = true,
            }
        }
    }
    flags
}

fn declared_boolean_bounds(
    module: &TerminalModule,
    machine: &terminal_psi::TerminalMachine,
    has_static_parameters: bool,
) -> [Option<bool>; 5] {
    let crash_bounds = match &machine.contract.declared_crash_routes {
        Some(routes) => {
            let flags = crash_flags(routes);
            [Some(flags[0]), Some(flags[1])]
        }
        None => [None, None],
    };
    let local_terminates = !has_static_parameters
        && module
            .execution
            .callables
            .machine_envelope(machine.id)
            .is_some_and(|envelope| {
                matches!(
                    &envelope.termination,
                    TerminalCallableTermination::Terminates { premises } if premises.is_empty()
                )
            });
    let diverge_bound =
        if machine.contract.termination == Termination::Terminates || local_terminates {
            None
        } else {
            Some(true)
        };
    [
        machine.contract.declared_suspension,
        machine.contract.declared_blocking,
        crash_bounds[0],
        crash_bounds[1],
        diverge_bound,
    ]
}

fn sort_dedup_if_needed<T: Ord>(items: &mut Vec<T>) {
    if items.len() <= 1 || items.windows(2).all(|pair| pair[0] < pair[1]) {
        return;
    }
    if !items.is_sorted() {
        items.sort_unstable();
    }
    items.dedup();
}

// The accumulated row is canonical. Incoming contract rows may still
// contain duplicates or arrive out of order.
fn union_services(target: &mut Vec<ServiceId>, source: &[ServiceId]) {
    if source.len() <= 4 && source.iter().all(|id| target.binary_search(id).is_ok()) {
        return;
    }
    if source.windows(2).all(|pair| pair[0] < pair[1]) {
        union_sorted_services(target, source);
    } else {
        target.extend_from_slice(source);
        sort_dedup_if_needed(target);
    }
}

fn join(target: &mut StaticReachTerm, source: &StaticReachTerm) {
    target.join(source);
}

fn position(machines: &[MachineId], dense: bool, machine: MachineId) -> Result<usize> {
    if dense {
        if let Some(index) = machine
            .get()
            .checked_sub(1)
            .and_then(|raw| usize::try_from(raw).ok())
            && index < machines.len()
        {
            return Ok(index);
        }
        return Err("static reach names an absent machine");
    }
    machines
        .binary_search(&machine)
        .map_err(|_| "static reach names an absent machine")
}

/// Apply selected callback arguments to a checked reach term. A dependency
/// without a matching actual remains a projection in the result.
pub fn substitute<'term>(
    term: &'term StaticReachTerm,
    arguments: &'term [StaticReachArgument],
    published: impl Fn(MachineId) -> Option<&'term StaticReachTerm>,
) -> Result<StaticReachTerm> {
    let mut answer = StaticReachTerm::default();
    let mut pending = vec![(term, arguments)];
    while let Some((term, arguments)) = pending.pop() {
        answer.extend_concrete(&term.concrete);
        for &requirement in &term.parameters {
            match arguments
                .iter()
                .find(|argument| argument.requirement == requirement)
            {
                Some(argument) => {
                    let selected = published(argument.selected)
                        .ok_or("selected callback has no published reach contract")?;
                    pending.push((selected, &argument.arguments));
                }
                None => answer.insert_parameter(requirement),
            }
        }
    }
    Ok(answer)
}

/// Apply selected callback arguments to a boolean operational dependency term
/// (suspension or blocking). A dependency without a matching actual remains a
/// projection in the result.
pub fn substitute_operational<'term>(
    term: &'term StaticOperationalTerm,
    arguments: &'term [StaticReachArgument],
    published: impl Fn(MachineId) -> Option<&'term StaticOperationalTerm>,
) -> Result<StaticOperationalTerm> {
    let mut answer = StaticOperationalTerm::default();
    let mut pending = vec![(term, arguments)];
    while let Some((term, arguments)) = pending.pop() {
        if term.concrete {
            return Ok(true.into());
        }
        for &requirement in &term.parameters {
            match arguments
                .iter()
                .find(|argument| argument.requirement == requirement)
            {
                Some(argument) => {
                    let selected = published(argument.selected)
                        .ok_or("selected callback has no published operational contract")?;
                    pending.push((selected, &argument.arguments));
                }
                None => answer.insert_parameter(requirement),
            }
        }
    }
    Ok(answer)
}

fn validate_arguments(
    machines: &[MachineId],
    dense_machines: bool,
    parameters: &[StaticReachParameter],
    owner: MachineId,
    arguments: &[StaticReachArgument],
) -> Result<()> {
    let mut pending = vec![(owner, arguments)];
    while let Some((owner, arguments)) = pending.pop() {
        if arguments.windows(2).any(|pair| {
            (pair[0].parameter, pair[0].requirement) >= (pair[1].parameter, pair[1].requirement)
        }) {
            return Err("static callback actuals repeat or reorder a parameter");
        }
        for argument in arguments {
            position(machines, dense_machines, argument.selected)?;
            if parameters
                .binary_search(&StaticReachParameter {
                    owner,
                    parameter: argument.parameter,
                    requirement: argument.requirement,
                })
                .is_err()
            {
                return Err("static callback actual has another originating requirement");
            }
            pending.push((argument.selected, &argument.arguments));
        }
    }
    Ok(())
}

/// The ordinary services reached by a closed application after its selected
/// callback sites have been accounted for separately. Recursive source states
/// may now be blocks of the same emitted machine.
pub fn fixed_specialization_reach(
    module: &TerminalModule,
    machine: &terminal_psi::TerminalMachine,
) -> Result<Vec<ServiceId>> {
    if let Some(ceiling) = &machine.declared_service_reach {
        return Ok(ceiling.clone());
    }
    let mut fixed = direct_service_reach(module, machine)?;
    for call in machine
        .module_invocations()
        .filter(|call| call.static_reach_binding.is_none())
    {
        let contract = module
            .invocation_machine_contract(call.inputs.callee, call.inputs.required_contract)
            .ok_or("fixed reach call has no exact public contract")?;
        union_services(&mut fixed, &contract.published_service_ceiling);
    }
    Ok(fixed)
}

pub fn direct_machine_service_reach(
    module: &TerminalModule,
    machine: &terminal_psi::TerminalMachine,
) -> Result<Vec<ServiceId>> {
    direct_service_reach(module, machine)
}

// Hybrid dense-bitset + sparse open-addressed set for `ServiceId`s: IDs in
// `1..=65_536` set a bit directly without hashing, while larger sparse IDs
// spill into a linear-probing table (0 is unused because `ServiceId` is nonzero).
const SERVICE_SET_MAX_DENSE_WORDS: usize = 1024;
const SERVICE_SET_SPARSE_INITIAL_SLOTS: usize = 16;

#[derive(Default)]
struct SeenServiceIds {
    dense_words: Vec<u64>, // Bit `id - 1` for `id <= SERVICE_SET_MAX_DENSE_WORDS * 64`.
    sparse_slots: Vec<u64>, // Power-of-two linear-probing table for sparse IDs; 0 = empty.
    sparse_len: usize,
}

impl SeenServiceIds {
    fn key_hash(raw_id: u64) -> usize {
        use std::hash::BuildHasher;
        arena::BuildIndexHasher.hash_one(raw_id) as usize
    }

    fn grow_sparse(&mut self, new_capacity: usize) {
        let mut rebuilt = vec![0u64; new_capacity];
        let mask = new_capacity - 1;
        for &existing in &self.sparse_slots {
            if existing != 0 {
                let mut slot_index = Self::key_hash(existing) & mask;
                while rebuilt[slot_index] != 0 {
                    slot_index = (slot_index + 1) & mask;
                }
                rebuilt[slot_index] = existing;
            }
        }
        self.sparse_slots = rebuilt;
    }

    fn insert(&mut self, id: ServiceId) -> bool {
        let raw_id = id.get();
        let zero_based = raw_id - 1;
        if zero_based < (SERVICE_SET_MAX_DENSE_WORDS as u64) * 64 {
            let word_index = (zero_based >> 6) as usize;
            if word_index >= self.dense_words.len() {
                self.dense_words.resize(word_index + 1, 0);
            }
            let bit_mask = 1u64 << (zero_based & 63);
            if (self.dense_words[word_index] & bit_mask) != 0 {
                return false;
            }
            self.dense_words[word_index] |= bit_mask;
            return true;
        }
        if self.sparse_slots.is_empty() {
            self.sparse_slots = vec![0u64; SERVICE_SET_SPARSE_INITIAL_SLOTS];
        }
        let mask = self.sparse_slots.len() - 1;
        let mut slot_index = Self::key_hash(raw_id) & mask;
        loop {
            let existing = self.sparse_slots[slot_index];
            if existing == raw_id {
                return false;
            }
            if existing == 0 {
                break;
            }
            slot_index = (slot_index + 1) & mask;
        }
        if self.sparse_len.saturating_add(1).saturating_mul(4)
            > self.sparse_slots.len().saturating_mul(3)
        {
            self.grow_sparse(self.sparse_slots.len().saturating_mul(2));
            let mask = self.sparse_slots.len() - 1;
            slot_index = Self::key_hash(raw_id) & mask;
            while self.sparse_slots[slot_index] != 0 {
                slot_index = (slot_index + 1) & mask;
            }
        }
        self.sparse_slots[slot_index] = raw_id;
        self.sparse_len += 1;
        true
    }
}

fn direct_service_reach(
    module: &TerminalModule,
    machine: &terminal_psi::TerminalMachine,
) -> Result<Vec<ServiceId>> {
    let mut direct = Vec::new();
    for invocation in machine.boundary_invocations() {
        let boundary = module
            .boundary_machine(invocation.boundary)
            .ok_or("static reach call has no exact boundary contract")?;
        direct.extend_from_slice(&boundary.published_service_ceiling);
    }
    for invocation in machine.callable_invocations() {
        let contract = module
            .execution
            .callables
            .contract(invocation.inputs.contract)
            .ok_or("static reach call has no exact runtime callable contract")?;
        direct.extend_from_slice(&contract.envelope.service_reach);
    }
    let mut seen_services = SeenServiceIds::default();
    let mut pending = Vec::new();
    for operation in UnoptimizedMachineBehavior::capture(machine).operations {
        if let UnoptimizedBehaviorOperation::InstructionService { service, .. } = operation {
            pending.push(service);
            while let Some(service) = pending.pop() {
                if !seen_services.insert(service) {
                    continue;
                }
                let index = module
                    .interfaces
                    .services
                    .binary_search_by_key(&service, |row| row.id)
                    .map_err(|_| "static reach instruction names an absent service")?;
                direct.push(service);
                pending.extend_from_slice(&module.interfaces.services[index].parents);
            }
        }
    }
    sort_dedup_if_needed(&mut direct);
    Ok(direct)
}

/// Generated access-view field accessors carry no source boundary declaration
/// or callable envelope; they execute directly without suspending, blocking, or
/// diverging, and their own `crash_routes` cover any crash behavior.
pub fn is_generated_accessor_boundary(
    module: &TerminalModule,
    boundary: semantic_vocabulary::BoundaryMachineId,
) -> bool {
    module.access.access_view_plans.iter().any(|plan| {
        plan.fields.iter().any(|field| {
            field
                .operations
                .iter()
                .any(|operation| operation.boundary == boundary)
        })
    })
}

fn direct_operational(
    module: &TerminalModule,
    machine: &terminal_psi::TerminalMachine,
) -> Result<[bool; 5]> {
    let own_crashes = direct_machine_crashes(machine);
    let mut flags = [false, false, own_crashes[0], own_crashes[1], false];
    for invocation in machine.boundary_invocations() {
        let boundary = module
            .boundary_machine(invocation.boundary)
            .ok_or("static reach call has no exact boundary contract")?;
        let crashes = crash_flags(&boundary.crash_routes);
        if let Some(envelope) = module
            .execution
            .callables
            .boundary_envelope(invocation.boundary)
        {
            flags[0] |= envelope.suspends;
            flags[1] |= envelope.blocks;
            flags[4] |= !matches!(
                envelope.termination,
                TerminalCallableTermination::Terminates { .. }
            );
        } else if is_generated_accessor_boundary(module, invocation.boundary) {
            flags[4] |= !boundary.unconditional_termination;
        } else {
            return Err("static reach call has no exact boundary operational contract");
        }
        flags[2] |= crashes[0];
        flags[3] |= crashes[1];
    }
    for invocation in machine.callable_invocations() {
        let contract = module
            .execution
            .callables
            .contract(invocation.inputs.contract)
            .ok_or("static reach call has no exact runtime callable contract")?;
        let crashes = crash_flags(&contract.proof.crash_routes);
        flags[0] |= contract.envelope.suspends;
        flags[1] |= contract.envelope.blocks;
        flags[2] |= crashes[0];
        flags[3] |= crashes[1];
        flags[4] |= !matches!(
            contract.envelope.termination,
            TerminalCallableTermination::Terminates { .. }
        );
    }
    Ok(flags)
}

/// This reads canonical calls, including cleanup calls. The caller checks each
/// supplied callback's refinement question separately before using the result.
/// The selected header must belong to the physical callee at the written call.
pub fn derive<'bounds>(
    module: &TerminalModule,
    parameters: &[StaticReachParameter],
    applications: &[StaticReachApplication],
    abstract_reach: impl Fn(MachineId) -> Option<Option<&'bounds [ServiceId]>>,
    selected_realization: impl Fn(&terminal_psi::MachineContract) -> Option<MachineId>,
) -> std::result::Result<Vec<StaticReachSummary>, DerivationError> {
    if module
        .machines
        .windows(2)
        .any(|pair| pair[0].id >= pair[1].id)
        || parameters.windows(2).any(|pair| pair[0] >= pair[1])
        || applications
            .windows(2)
            .any(|pair| (pair[0].caller, pair[0].site) >= (pair[1].caller, pair[1].site))
    {
        return Err("static reach coordinates are not strictly ordered".into());
    }
    let machines = module
        .machines
        .iter()
        .map(|machine| machine.id)
        .collect::<Vec<_>>();
    let dense_machines = machines
        .iter()
        .enumerate()
        .all(|(index, id)| id.get() == (index as u64) + 1);
    let mut has_parameters = vec![false; machines.len()];
    let mut projections = Vec::with_capacity(parameters.len());
    for parameter in parameters {
        let owner_idx = position(&machines, dense_machines, parameter.owner)?;
        has_parameters[owner_idx] = true;
        let req_slot = position(&machines, dense_machines, parameter.requirement)?;
        let requirement = &module.machines[req_slot];
        if module.machine_has_body(req_slot) || requirement.declaration.is_some() {
            return Err("static callback projection has an executable requirement".into());
        }
        projections.push(parameter.requirement);
    }
    sort_dedup_if_needed(&mut projections);
    for application in applications {
        position(&machines, dense_machines, application.caller)?;
        position(&machines, dense_machines, application.callee)?;
        validate_arguments(
            &machines,
            dense_machines,
            parameters,
            application.callee,
            &application.arguments,
        )?;
    }
    let mut rows = Vec::with_capacity(machines.len());
    let mut operational_rows: Vec<[StaticOperationalTerm; 5]> = Vec::with_capacity(machines.len());
    let mut fixed = Vec::with_capacity(machines.len());
    let mut operational_fixed = Vec::with_capacity(machines.len());
    let mut declared_bounds = Vec::with_capacity(machines.len());
    for (machine_idx, machine) in module.machines.iter().enumerate() {
        let is_projection = projections.binary_search(&machine.id).is_ok();
        let term = if is_projection {
            Some(StaticReachTerm {
                concrete: Vec::new(),
                parameters: vec![machine.id],
            })
        } else if let Some(reach) = &machine.declared_service_reach {
            Some(StaticReachTerm {
                concrete: reach.clone(),
                parameters: Vec::new(),
            })
        } else if module.machine_has_body(machine_idx) {
            Some(StaticReachTerm::default())
        } else if let Some(reach) = abstract_reach(machine.id) {
            match reach {
                Some(reach) => Some(StaticReachTerm {
                    concrete: reach.to_vec(),
                    parameters: Vec::new(),
                }),
                None if !module.machine_has_body(machine_idx) && has_parameters[machine_idx] => {
                    Some(StaticReachTerm::default())
                }
                None => None,
            }
        } else {
            module
                .execution
                .callables
                .machine_envelope(machine.id)
                .map(|envelope| StaticReachTerm {
                    concrete: envelope.service_reach.clone(),
                    parameters: Vec::new(),
                })
                .or_else(|| Some(StaticReachTerm::default()))
        };
        let crashes = crash_flags(&machine.crash_routes);
        let may_diverge = machine.contract.termination != Termination::Terminates
            && !module
                .execution
                .callables
                .machine_envelope(machine.id)
                .is_some_and(|envelope| {
                    matches!(
                        envelope.termination,
                        terminal_psi::TerminalCallableTermination::Terminates { .. }
                    )
                });
        let operational = if is_projection {
            [
                ContractDependency::parameter(machine.id, machine.published_may_suspend),
                ContractDependency::parameter(machine.id, machine.published_may_block),
                ContractDependency::parameter(machine.id, crashes[0]),
                ContractDependency::parameter(machine.id, crashes[1]),
                ContractDependency::parameter(machine.id, may_diverge),
            ]
        } else if !module.machine_has_body(machine_idx) {
            [
                machine.published_may_suspend.into(),
                machine.published_may_block.into(),
                crashes[0].into(),
                crashes[1].into(),
                may_diverge.into(),
            ]
        } else {
            [
                false.into(),
                false.into(),
                false.into(),
                false.into(),
                may_diverge.into(),
            ]
        };
        let bodyless = !module.machine_has_body(machine_idx);
        fixed.push(bodyless || machine.declared_service_reach.is_some());
        operational_fixed.push(bodyless);
        declared_bounds.push(if bodyless {
            [None; 5]
        } else {
            declared_boolean_bounds(module, machine, has_parameters[machine_idx])
        });
        rows.push(term);
        operational_rows.push(operational);
    }
    let mut contributions = Vec::with_capacity(machines.len());
    let mut pred_edges = Vec::new();
    let mut used = vec![false; applications.len()];
    for (caller, machine) in module.machines.iter().enumerate() {
        let mut calls = Vec::new();
        for invocation in machine.module_invocations() {
            if projections.binary_search(&invocation.inputs.callee).is_ok()
                && !invocation.static_reach_binding.is_some_and(|parameter| {
                    parameters
                        .binary_search(&StaticReachParameter {
                            owner: machine.id,
                            parameter,
                            requirement: invocation.inputs.callee,
                        })
                        .is_ok()
                })
            {
                return Err(DerivationError {
                    reason: "abstract callback call lost its exact originating parameter",
                    call: Some(CallContext {
                        caller: machine.id,
                        site: invocation.site,
                        callee: invocation.inputs.callee,
                        binding: invocation.static_reach_binding,
                        parameters: parameters
                            .iter()
                            .copied()
                            .filter(|row| {
                                row.owner == machine.id
                                    || row.requirement == invocation.inputs.callee
                            })
                            .collect(),
                    }),
                });
            }
            let application = applications
                .binary_search_by_key(&(machine.id, invocation.site), |row| (row.caller, row.site))
                .ok();
            let callee = position(&machines, dense_machines, invocation.inputs.callee)?;
            if let Some(contract) = invocation.inputs.required_contract {
                if application.is_some() {
                    return Err("a static substitution changed its required public contract".into());
                }
                let header = module
                    .declaration_contract(contract)
                    .filter(|header| selected_realization(header) == Some(invocation.inputs.callee))
                    .ok_or("static reach call has no exact public contract")?;
                let crashes = crash_flags(&header.crash_routes);
                calls.push(Contribution::Fixed {
                    reach: header.published_service_ceiling.clone(),
                    operational: [
                        header.published_may_suspend,
                        header.published_may_block,
                        crashes[0],
                        crashes[1],
                        header.termination != Termination::Terminates,
                    ],
                });
            } else {
                let arguments = if let Some(index) = application {
                    let application = &applications[index];
                    if application.callee != invocation.inputs.callee {
                        return Err("static substitution names another called machine".into());
                    }
                    used[index] = true;
                    &application.arguments[..]
                } else {
                    &[]
                };
                let mut pending = arguments.iter().collect::<Vec<_>>();
                while let Some(argument) = pending.pop() {
                    pred_edges.push((
                        position(&machines, dense_machines, argument.selected)?,
                        caller,
                    ));
                    pending.extend(&argument.arguments);
                }
                pred_edges.push((callee, caller));
                calls.push(Contribution::Call {
                    callee,
                    arguments,
                    reach_only: false,
                });
            }
        }
        for tail_callee in machine
            .call_formations
            .iter()
            .filter_map(|formation| formation.tail_callee)
        {
            let callee = position(&machines, dense_machines, tail_callee)?;
            pred_edges.push((callee, caller));
            calls.push(Contribution::OperationalCall { callee });
        }
        let direct = direct_service_reach(module, machine)?;
        let direct_ops = direct_operational(module, machine)?;
        if !direct.is_empty() || direct_ops.iter().any(|&flag| flag) {
            calls.push(Contribution::Fixed {
                reach: direct,
                operational: direct_ops,
            });
        }
        contributions.push(calls);
    }
    if used.iter().any(|used| !used) {
        return Err("static callback substitution has no exact lowered invocation".into());
    }
    sort_dedup_if_needed(&mut pred_edges);
    let mut pred_offsets = vec![0usize; machines.len() + 1];
    for &(callee, _) in &pred_edges {
        pred_offsets[callee + 1] += 1;
    }
    for machine_index in 0..machines.len() {
        pred_offsets[machine_index + 1] += pred_offsets[machine_index];
    }
    let pred_callers: Vec<usize> = pred_edges.into_iter().map(|(_, caller)| caller).collect();
    let propagate = |rows: &mut [Option<StaticReachTerm>],
                     operational_rows: &mut [[StaticOperationalTerm; 5]],
                     conservative: &[bool; 5],
                     initial_pending: Vec<usize>|
     -> Result<()> {
        let mut pending = initial_pending;
        let mut queued = vec![false; machines.len()];
        for &caller in &pending {
            queued[caller] = true;
        }
        let mut cursor = 0;
        while cursor < pending.len() {
            let caller = pending[cursor];
            cursor += 1;
            queued[caller] = false;
            let mut changed = false;
            if !fixed[caller] {
                let mut next = StaticReachTerm::default();
                for contribution in &contributions[caller] {
                    match contribution {
                        Contribution::Fixed { reach, .. } => next.extend_concrete(reach),
                        Contribution::Call {
                            callee, arguments, ..
                        } => {
                            let callee = rows[*callee]
                                .as_ref()
                                .ok_or("open call reach has no originating static parameter")?;
                            join(
                                &mut next,
                                &substitute(callee, arguments, |selected| {
                                    position(&machines, dense_machines, selected)
                                        .ok()
                                        .and_then(|position| rows[position].as_ref())
                                })?,
                            );
                        }
                        Contribution::OperationalCall { .. } => {}
                    }
                }
                if rows[caller].as_ref() != Some(&next) {
                    rows[caller] = Some(next);
                    changed = true;
                }
            }
            if !operational_fixed[caller] {
                let mut next_ops: [StaticOperationalTerm; 5] = Default::default();
                let declared = declared_bounds[caller];
                for contribution in &contributions[caller] {
                    match contribution {
                        Contribution::Fixed { operational, .. } => {
                            for axis in 0..5 {
                                if operational[axis] {
                                    next_ops[axis] = true.into();
                                }
                            }
                        }
                        Contribution::Call {
                            callee,
                            arguments,
                            reach_only: false,
                        } => {
                            for axis in 0..5 {
                                let substituted = substitute_operational(
                                    &operational_rows[*callee][axis],
                                    arguments,
                                    |selected| {
                                        position(&machines, dense_machines, selected)
                                            .ok()
                                            .map(|position| &operational_rows[position][axis])
                                    },
                                )?;
                                next_ops[axis].join(&substituted);
                            }
                        }
                        Contribution::Call {
                            reach_only: true, ..
                        } => {}
                        Contribution::OperationalCall { callee } => {
                            for axis in 0..5 {
                                next_ops[axis].join(&operational_rows[*callee][axis]);
                            }
                        }
                    }
                }
                // An authored empty crash ceiling (`declared == Some(false)`)
                // excludes that cause (disproved in stage 06). An authored
                // non-empty ceiling (`suspends`, `blocks`, `crashes Cause`)
                // without any callback dependency stays conservative (`true`),
                // and omitting `terminates` always publishes `NoGuarantee` (`true`).
                for axis in 0..5 {
                    if (axis == 2 || axis == 3) && declared[axis] == Some(false) {
                        next_ops[axis] = false.into();
                    } else if axis == 4 && declared[4] == Some(true) {
                        next_ops[4] = true.into();
                    } else if conservative[axis]
                        && declared[axis] == Some(true)
                        && !next_ops[axis].possible()
                    {
                        next_ops[axis] = true.into();
                    }
                }
                if operational_rows[caller] != next_ops {
                    operational_rows[caller] = next_ops;
                    changed = true;
                }
            }
            if changed {
                let start = pred_offsets[caller];
                let end = pred_offsets[caller + 1];
                for &caller in &pred_callers[start..end] {
                    if !queued[caller] {
                        queued[caller] = true;
                        pending.push(caller);
                    }
                }
            }
        }
        Ok(())
    };
    propagate(
        &mut rows,
        &mut operational_rows,
        &[false; 5],
        (0..machines.len()).collect(),
    )?;
    // Apply conservative authored ceilings after the body-derived fixed point
    // settles so wrappers that genuinely forward a binder keep their binder
    // term, while bodies with an authored `suspends`/`blocks`/`crashes Cause`
    // and no binder dependency publish `true` and propagate it to their callers.
    let mut conservative_seeds = Vec::new();
    for index in 0..machines.len() {
        if operational_fixed[index] {
            continue;
        }
        let declared = declared_bounds[index];
        if (0..4)
            .any(|axis| declared[axis] == Some(true) && !operational_rows[index][axis].possible())
        {
            conservative_seeds.push(index);
        }
    }
    if !conservative_seeds.is_empty() {
        propagate(
            &mut rows,
            &mut operational_rows,
            &[true, true, true, true, false],
            conservative_seeds,
        )?;
    }
    Ok(machines
        .into_iter()
        .zip(rows)
        .zip(operational_rows)
        .filter_map(
            |((machine, term), [suspension, blocking, trap, abort, termination])| {
                term.map(|term| StaticReachSummary {
                    machine,
                    term,
                    suspension,
                    blocking,
                    crashes: [trap, abort],
                    termination,
                })
            },
        )
        .collect())
}

/// Substitute one call without rebuilding the module-wide dependency graph.
/// The summaries have already been authenticated against those lowered calls.
pub fn applied_reach(
    summaries: &[StaticReachSummary],
    application: &StaticReachApplication,
) -> Result<StaticReachTerm> {
    let published = |id| {
        summaries
            .binary_search_by_key(&id, |row| row.machine)
            .ok()
            .map(|position| &summaries[position].term)
    };
    let callee = published(application.callee)
        .ok_or("static application has no published generic reach contract")?;
    substitute(callee, &application.arguments, published)
}

/// Commit portable parameter/member identities rather than allocation-local
/// machine IDs. Reordering calls cannot change this normalized interface.
pub fn template_commitment<'identity>(
    base: [u8; 32],
    fixed: &[ServiceId],
    projections: impl IntoIterator<Item = (u32, &'identity str)>,
    invocations: &[terminal_psi::TerminalCallableInvocation],
    suspension: &ContractDependency<bool, Vec<u32>>,
    blocking: &ContractDependency<bool, Vec<u32>>,
    crashes: &[ContractDependency<bool, Vec<u32>>; 2],
    termination: &ContractDependency<bool, Vec<u32>>,
    write_frame: &terminal_psi::PortableWriteFrameDependency,
    service_identity: impl Fn(ServiceId) -> Option<&'identity str>,
) -> Result<[u8; 32]> {
    if !suspension.is_normalized()
        || !blocking.is_normalized()
        || !crashes[0].is_normalized()
        || !crashes[1].is_normalized()
        || !termination.is_normalized()
    {
        return Err("generic operational dependency is not normalized");
    }
    let mut services = fixed
        .iter()
        .map(|service| {
            service_identity(*service)
                .filter(|identity| !identity.is_empty())
                .ok_or("generic reach has no exact service identity")
        })
        .collect::<Result<Vec<_>>>()?;
    sort_dedup_if_needed(&mut services);
    let mut projections = projections.into_iter().collect::<Vec<_>>();
    if projections.iter().any(|(_, identity)| identity.is_empty()) {
        return Err("generic reach has no exact callback member identity");
    }
    sort_dedup_if_needed(&mut projections);
    let mut digest = crate::digest_encoder::DomainDigestEncoder::new(
        b"omega.generic-callable-reach-contract.v4\0",
    );
    digest.raw(&base);
    digest.len(services.len());
    for identity in services {
        digest.bytes(identity.as_bytes());
    }
    let mut entries = invocations
        .iter()
        .map(|entry| match entry {
            terminal_psi::TerminalCallableInvocation::Parameter(position) => {
                Ok((0, *position, "", &[][..]))
            }
            terminal_psi::TerminalCallableInvocation::ProjectedParameter { parameter, path } => {
                Ok((2, *parameter, "", path.as_slice()))
            }
            terminal_psi::TerminalCallableInvocation::Service(service) => {
                service_identity(*service)
                    .filter(|identity| !identity.is_empty())
                    .map(|identity| (1, 0, identity, &[][..]))
                    .ok_or("generic invocation has no exact service identity")
            }
        })
        .collect::<Result<Vec<_>>>()?;
    sort_dedup_if_needed(&mut entries);
    digest.len(entries.len());
    for (kind, position, identity, path) in entries {
        digest.raw(&[kind]);
        digest.raw(&position.to_le_bytes());
        digest.bytes(identity.as_bytes());
        if kind == 2 {
            use semantic_vocabulary::InvocationPathSegment as Step;
            digest.len(path.len());
            for step in path {
                match step {
                    Step::Field(name) | Step::Case(name) => {
                        digest.raw(&[if matches!(step, Step::Field(_)) { 1 } else { 3 }]);
                        digest.bytes(name.as_bytes());
                    }
                    Step::FixedIndex(index) => {
                        digest.raw(&[2]);
                        digest.raw(&index.to_le_bytes());
                    }
                    Step::Referent => digest.raw(&[4]),
                    Step::Element => digest.raw(&[5]),
                }
            }
        }
    }
    digest.len(projections.len());
    for (parameter, identity) in projections {
        digest.raw(&parameter.to_le_bytes());
        digest.bytes(identity.as_bytes());
    }
    for term in [suspension, blocking, &crashes[0], &crashes[1], termination] {
        digest.byte(u8::from(term.concrete));
        digest.len(term.parameters.len());
        for parameter in &term.parameters {
            digest.u64(u64::from(*parameter));
        }
    }
    terminal_psi::hash_portable_write_frame_dependency(&mut digest, write_frame);
    Ok(digest.finish())
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        BlockId, BoundaryMachineId, BoundaryRequirementKind, ContractId, EdgeId, OperationId,
        StructuralTypeId,
    };
    use terminal_psi::{
        Block, BoundaryDeclarationRole, BoundaryMachineDeclaration, BoundaryMachineResult,
        MachineContract, NominalDeclarationIdentity, Operation, OperationResult,
        RegisterTargetApplicability, TerminalAccessFieldPlan, TerminalAccessViewPlan,
        TerminalAccessor, TerminalAccessorKind, TerminalIdentityIndex, TerminalMachine,
        TerminalMachineResult,
    };

    #[test]
    fn service_union_grows_only_for_missing_ids() {
        let [a, b, c, d, e, f] = [1, 2, 5, 9, 12, 15].map(|id| ServiceId::new(id).unwrap());
        let mut services = Vec::with_capacity(5);
        services.extend_from_slice(&[b, c, d]);
        let capacity = services.capacity();
        union_services(&mut services, &[a, c, e]);
        assert_eq!(services, [a, b, c, d, e]);
        assert_eq!(services.capacity(), capacity);
        union_services(&mut services, &[a, b, c, d, e]);
        assert_eq!(services, [a, b, c, d, e]);
        assert_eq!(services.capacity(), capacity);

        union_services(&mut services, &[f, a, f]);
        assert_eq!(services, [a, b, c, d, e, f]);
    }

    fn boundary_call_module(register_accessor_plan: bool) -> (TerminalModule, TerminalMachine) {
        let machine_id = MachineId::new(1).unwrap();
        let boundary_id = BoundaryMachineId::new(1).unwrap();
        let mut module = TerminalModule::for_entry(machine_id);
        module
            .interfaces
            .boundary_machines
            .push(BoundaryMachineDeclaration {
                id: boundary_id,
                declaration: None,
                numeric_intrinsic: None,
                role: BoundaryDeclarationRole::Callable,
                kind: BoundaryRequirementKind::Machine,
                completion: semantic_vocabulary::BoundaryCompletion::NormalReturn,
                unconditional_termination: register_accessor_plan,
                identity: TerminalIdentityIndex(0),
                owner: NominalDeclarationIdentity::new(TerminalIdentityIndex(0)),
                attachment: None,
                parameter_order: Vec::new(),
                scalar_parameters: Vec::new(),
                scalar_secret_parameters: Vec::new(),
                crash_routes: Vec::new(),
                structural_parameters: Vec::new(),
                result: BoundaryMachineResult::Unit,
                result_lifetimes: None,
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
        if register_accessor_plan {
            let carrier = StructuralTypeId::new(1).unwrap();
            let layout = layout_plans::LayoutPlanReport {
                schema_report_fingerprint: 1,
                entries: vec![layout_plans::LayoutFieldEntryReport {
                    field: "word".into(),
                    member_identity: None,
                    placement: layout_plans::LayoutPlacementReport::At { offset: 0 },
                }],
                offsets: None,
                size: Some(8),
                align: 8,
            };
            let access = access_admission::AccessFields::inaccessible(&layout).unwrap();
            let placement = access_admission::validate_placement(
                layout,
                access,
                access_vocabulary::BoundaryReach::from_services([]),
            )
            .unwrap();
            module
                .access
                .access_view_plans
                .push(TerminalAccessViewPlan {
                    carrier,
                    schema: carrier,
                    view_identity: TerminalIdentityIndex(0),
                    policy_identity: TerminalIdentityIndex(0),
                    policy_plan_machine_identity: TerminalIdentityIndex(0),
                    schema_identity: TerminalIdentityIndex(0),
                    placement,
                    fields: vec![TerminalAccessFieldPlan {
                        access_slot: 0,
                        view_field: TerminalIdentityIndex(0),
                        schema_field: TerminalIdentityIndex(0),
                        accessor: carrier,
                        operations: vec![TerminalAccessor {
                            boundary: boundary_id,
                            kind: TerminalAccessorKind::Read,
                        }],
                    }],
                });
        }
        let entry = BlockId::new(1).unwrap();
        let mut block = Block::plain(
            entry,
            Vec::new(),
            Terminator::ReturnUnit {
                edge: EdgeId::new(1).unwrap(),
                cleanup_actions: Vec::new().into(),
            },
        );
        block.operations.push(Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Unit,
            OperationKind::BoundaryCall {
                boundary: boundary_id,
                arguments: Vec::new().into(),
                structural_arguments: Vec::new().into(),
                completion_receipts: Vec::new().into(),
                requirement_obligations: Vec::new().into(),
            },
        ));
        let machine = TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            id: machine_id,
            attachment: None,
            ranked_scc: None,
            structural_places: Default::default(),
            block_entry_claims: Default::default(),
            call_formations: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry,
            blocks: vec![block].into(),
            contract: MachineContract {
                result: TerminalMachineResult::Unit,
                ..MachineContract::empty(ContractId::new(1).unwrap())
            },
        };
        (module, machine)
    }

    #[test]
    fn generated_accessor_boundary_uses_pure_operational_contract_and_ordinary_missing_envelope_rejects()
     {
        let (positive_module, positive_machine) = boundary_call_module(true);
        assert_eq!(
            direct_operational(&positive_module, &positive_machine),
            Ok([false, false, false, false, false])
        );

        let (negative_module, negative_machine) = boundary_call_module(false);
        assert_eq!(
            direct_operational(&negative_module, &negative_machine),
            Err("static reach call has no exact boundary operational contract")
        );
    }

    #[test]
    fn evidence_binder_members_share_parameter_position_with_distinct_requirements() {
        let owner = MachineId::new(1).unwrap();
        let member_a = MachineId::new(2).unwrap();
        let member_b = MachineId::new(3).unwrap();
        let impl_a = MachineId::new(4).unwrap();
        let impl_b = MachineId::new(5).unwrap();
        let machines = [owner, member_a, member_b, impl_a, impl_b];
        let parameters = [
            StaticReachParameter {
                owner,
                parameter: 0,
                requirement: member_a,
            },
            StaticReachParameter {
                owner,
                parameter: 0,
                requirement: member_b,
            },
        ];
        let ordered = [
            StaticReachArgument {
                parameter: 0,
                requirement: member_a,
                selected: impl_a,
                arguments: Vec::new(),
                conformance: 0,
            },
            StaticReachArgument {
                parameter: 0,
                requirement: member_b,
                selected: impl_b,
                arguments: Vec::new(),
                conformance: 1,
            },
        ];
        assert_eq!(
            validate_arguments(&machines, false, &parameters, owner, &ordered),
            Ok(())
        );

        let service_a = ServiceId::new(1).unwrap();
        let published = |machine| match machine {
            id if id == impl_a => Some(StaticReachTerm {
                concrete: vec![service_a],
                parameters: Vec::new(),
            }),
            id if id == impl_b => Some(StaticReachTerm::default()),
            _ => None,
        };
        let impl_a_term = published(impl_a).unwrap();
        let impl_b_term = published(impl_b).unwrap();
        let lookup = |machine| match machine {
            id if id == impl_a => Some(&impl_a_term),
            id if id == impl_b => Some(&impl_b_term),
            _ => None,
        };
        let calls_only_b = StaticReachTerm {
            concrete: Vec::new(),
            parameters: vec![member_b],
        };
        let calls_only_a = StaticReachTerm {
            concrete: Vec::new(),
            parameters: vec![member_a],
        };
        assert_eq!(
            substitute(&calls_only_b, &ordered, lookup),
            Ok(StaticReachTerm::default())
        );
        assert_eq!(
            substitute(&calls_only_a, &ordered, lookup),
            Ok(StaticReachTerm {
                concrete: vec![service_a],
                parameters: Vec::new(),
            })
        );

        // Negative twin: repeating the same (parameter, requirement) or reversing order rejects.
        let duplicate = [ordered[0].clone(), ordered[0].clone()];
        assert_eq!(
            validate_arguments(&machines, false, &parameters, owner, &duplicate),
            Err("static callback actuals repeat or reorder a parameter")
        );
        let reversed = [ordered[1].clone(), ordered[0].clone()];
        assert_eq!(
            validate_arguments(&machines, false, &parameters, owner, &reversed),
            Err("static callback actuals repeat or reorder a parameter")
        );
    }

    #[test]
    fn seen_service_ids_handles_dense_word_boundaries_and_sparse_overflow() {
        let mut seen = SeenServiceIds::default();
        for raw_id in [1u64, 64, 65, 128, 129, 65_536] {
            let service = ServiceId::new(raw_id).unwrap();
            assert!(seen.insert(service));
            assert!(!seen.insert(service));
        }
        for offset in (0u64..32).rev() {
            let service = ServiceId::new(100_000 + offset * 17).unwrap();
            assert!(seen.insert(service));
            assert!(!seen.insert(service));
        }
        for offset in 0u64..32 {
            let service = ServiceId::new(100_000 + offset * 17).unwrap();
            assert!(!seen.insert(service));
        }
    }
}
