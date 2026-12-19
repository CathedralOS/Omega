// We symbolically execute a selected entry machine (or a readiness continuation
// resumed after a parked host call) over a worklist (`Frontier`) of `Execution`
// states to prove that every reachable spin wait on fresh, unescaped storage
// can make progress. Borrow arguments identify the same `Storage` allocation
// across checked calls and jumps, while scalar facts and path conditions narrow
// which words can reach a wait.
//
// Each step in `advance` either steps a single operation, pushes a local callee
// frame (or applies its cached `SpinWait` summary), replays an imported effect
// summary, or frames an opaque boundary return. Whenever a path hits a cutoff
// (frontier overflow, opaque return, or unproved recursion), we cannot assume
// the dropped suffix is safe: `inspect_suffix` checks every wait still owed in
// the caller's stack via `continuation::unproved`, and `record_unmodeled_spin`
// captures any spinning frame whose cycle is not backed by async-shared storage.
//
// This module proves progress only for private or explicitly tracked
// async-shared storage (`async_shared_allocations`). Cross-worker lock ordering
// is delegated to `super::lock_order::check_execution_order` once the worklist
// drains; `serial` starts true only for closed executable entries without
// interrupts or runtime task activations, and drops to false as soon as any
// unmodeled boundary or cutoff could allow concurrent overlap.

#[path = "activation/activation.rs"]
mod activation;
mod aggregate;
mod atomic_attempt;
mod computed;
mod continuation;
mod control;
#[path = "effects/effects.rs"]
mod effects;
pub use effects::NormalEffects;
pub(super) use effects::{guard_locks, normal_effects};
mod opaque_calls;
mod operands;
mod owned_steps;
mod readiness;
pub use readiness::{PausedCall, ProgressStart};
#[path = "storage/storage.rs"]
mod storage;
#[path = "successor/successor.rs"]
mod successor;
mod wait;

use super::progress::{PrivateWaitFailure, ProgressFailure, ProgressScope, ScalarFact};
use super::selected::{BoundaryResolver, SelectedCall, Summaries};
use super::spin::{
    AtomicCycleStatus, atomic_dependent_cycle_status, may_any_machine_spin, may_spin,
    spin_observation,
};
use activation::{Bindings, Destination, Frame, ScalarArguments};
use control::{Execution, Frontier};
use semantic_vocabulary::BoundaryMachineId;
use std::rc::Rc;
use storage::{Location, Storage};
use terminal_psi::{StructuralAccess, TerminalAffineCleanupAction, TerminalModule, Terminator};

fn may_wait_locally(module: &TerminalModule, boundary: BoundaryResolver<'_>) -> bool {
    let has_atomic_storage = module.types.structural_types.iter().any(|ty| {
        matches!(ty.shape, terminal_psi::StructuralTypeShape::AtomicCell(_))
            || ty
                .shape
                .fields()
                .any(|field| field.field_type.atomic_cell_type().is_some())
    });
    has_atomic_storage && may_any_machine_spin(module, boundary)
}

pub fn private_wait_failure<'a>(
    module: &TerminalModule,
    start: impl Into<ProgressStart<'a>>,
    scope: ProgressScope,
    boundary: impl Fn(BoundaryMachineId) -> Option<SelectedCall>,
) -> Option<PrivateWaitFailure> {
    let imported_obligations = module
        .interfaces
        .boundary_machines
        .iter()
        .any(|row| boundary(row.id).is_some_and(|call| call.owes_import_progress()));
    if !imported_obligations
        && !may_wait_locally(module, &boundary)
        && module
            .interfaces
            .installed_interrupt_registrations
            .is_empty()
    {
        return None;
    }
    check_private_wait(module, start.into(), scope, &boundary, imported_obligations)
}

fn check_private_wait(
    module: &TerminalModule,
    start: ProgressStart<'_>,
    scope: ProgressScope,
    boundary: BoundaryResolver<'_>,
    imported_obligations: bool,
) -> Option<PrivateWaitFailure> {
    let (entry, paused) = match start {
        ProgressStart::Entry(entry) => (entry, None),
        ProgressStart::Readiness {
            entry,
            callers,
            parked,
            boundary,
        } => (entry, Some((callers, parked, boundary))),
    };
    let selected_entry = match module.machine(entry) {
        Some(machine) => machine,
        None => {
            return paused.map(|(_, parked, _)| PrivateWaitFailure {
                machine: parked.machine,
                operation: parked.operation,
                cause: ProgressFailure::UnprovedContinuation,
            });
        }
    };
    let mut paths = Frontier::default();
    if let Some((callers, parked, boundary)) = paused {
        match readiness::continuation(module, entry, callers, parked, boundary) {
            Ok(path) => {
                if paths.queue(path).is_err() {
                    return Some(PrivateWaitFailure {
                        machine: parked.machine,
                        operation: parked.operation,
                        cause: ProgressFailure::UnprovedContinuation,
                    });
                }
            }
            Err(failure) => return Some(failure),
        }
    } else {
        let mut root_bindings = Bindings::entry(module, selected_entry);
        if crate::inhabitation::predicates_are_false_with(&selected_entry.requires, |value| {
            root_bindings.fact(&value)?.known_integer()
        }) {
            return None;
        }
        let mut memory = Storage::default();
        for parameter in &selected_entry.structural_parameters {
            let home = if parameter.access == StructuralAccess::SharedBorrow {
                Location::input(parameter.place)
            } else {
                memory.input()
            };
            root_bindings.places.insert(parameter.place, home);
        }
        if let Some((operation, wait)) = spin_observation(module, selected_entry) {
            if let Err(cause) = entry_wait(
                &wait,
                &root_bindings,
                &mut memory,
                &selected_entry.requires,
                scope,
            ) {
                return Some(PrivateWaitFailure {
                    machine: entry,
                    operation,
                    cause,
                });
            }
            return super::lock_order::check_execution_order(
                module,
                entry,
                boundary,
                false,
                false,
                scope == ProgressScope::OpenInterface,
                false,
            );
        }
        let entry = Frame::enter(selected_entry, root_bindings, Destination::Unit)?;
        let _ = paths.queue(Execution {
            stack: vec![Rc::new(entry)],
            memory,
            coverage: Default::default(),
        });
    }
    // Entry-value identities belong to a fresh invocation. A continuation starts
    // with only the facts established for its surviving storage.
    let requirements = if paused.is_some() {
        &[][..]
    } else {
        &selected_entry.requires
    };
    let mut summaries = Summaries::default();
    let computed = computed::Invocations::new(selected_entry.id);
    let mut unproved = None;
    // A complete synchronous traversal has already checked each worker with the
    // storage left by the preceding step. A scheduled task or installed interrupt
    // handler can overlap a step.
    let mut serial = scope == ProgressScope::Executable
        && paused.is_none()
        && module
            .interfaces
            .installed_interrupt_registrations
            .is_empty()
        && !module
            .execution
            .task_activation_demands
            .iter()
            .any(|demand| {
                matches!(
                    demand.origin,
                    terminal_psi::TerminalActivationOrigin::TaskRuntime(_)
                )
            });
    let mut bailed_out = false;
    let mut bailed_spin_site = None;
    let record_unmodeled_spin = |stack: &[Rc<Frame<'_>>],
                                 async_shared: &[(
        usize,
        Vec<terminal_psi::StructuralPathSegment>,
    )],
                                 site: &mut Option<(
        semantic_vocabulary::MachineId,
        semantic_vocabulary::OperationId,
    )>| {
        if site.is_some() {
            return;
        }
        for frame in stack.iter().rev() {
            if may_spin(module, frame.machine) && spin_observation(module, frame.machine).is_none()
            {
                let unproved_spin =
                    match atomic_dependent_cycle_status(module, frame.machine, boundary) {
                        AtomicCycleStatus::None => false,
                        AtomicCycleStatus::PrivateOrUnresolved => true,
                        AtomicCycleStatus::SharedParameters(params) => !params.iter().all(|&idx| {
                            frame
                                .machine
                                .structural_parameters
                                .get(idx)
                                .is_some_and(|formal| {
                                    frame.async_shared_places.contains(&formal.place)
                                        || frame.bindings.places.get(&formal.place).is_some_and(
                                            |loc| {
                                                loc.is_async_shared(async_shared)
                                                    || (scope == ProgressScope::OpenInterface
                                                        && loc.only_shared_inputs())
                                            },
                                        )
                                })
                        }),
                    };
                if unproved_spin
                    && let Some(op) = frame
                        .block
                        .operations
                        .get(frame.position)
                        .or_else(|| frame.block.operations.first())
                        .or_else(|| frame.machine.operations().next())
                {
                    *site = Some((frame.machine.id, op.id));
                    break;
                }
            }
        }
    };
    while let Some(mut path) = paths.next() {
        let outcome = advance(
            module,
            boundary,
            &mut summaries,
            &computed,
            &mut path,
            &mut serial,
            requirements,
            scope,
            paused.is_some(),
        );
        // Repeating a control coordinate does not prove the same storage
        // facts. A cutoff still owes every wait in the caller's suffix.
        let mut inspect_suffix = |path: &Execution<'_>| {
            if path.stack.is_empty() {
                return;
            }
            serial = false;
            bailed_out = true;
            record_unmodeled_spin(
                &path.stack,
                &path.memory.async_shared_allocations,
                &mut bailed_spin_site,
            );
            if let Some(failure) = continuation::unproved(
                module,
                &path.stack,
                boundary,
                &computed,
                &mut summaries,
                imported_obligations,
                paused.is_some(),
                &path.memory.async_shared_allocations,
                scope,
            ) {
                unproved.get_or_insert(failure);
            }
        };
        let mut enqueue = |next| {
            if let Err(dropped) = paths.queue(next)
                && (paused.is_some() || !dropped.memory.conditions.awaits_provider())
            {
                inspect_suffix(&dropped);
            }
        };
        match outcome {
            Some(Advance::Continue) => enqueue(path),
            Some(Advance::Fork(arms)) => path.fork(&arms, enqueue),
            // A definite deadlock on any reachable path settles the verdict immediately;
            // weaker `Unproved` results are held so a later path can still report deadlock.
            Some(Advance::Blocked(failure)) if failure.cause == ProgressFailure::Deadlock => {
                return Some(failure);
            }
            Some(Advance::Blocked(failure)) => {
                unproved.get_or_insert(failure);
            }
            Some(Advance::Terminated | Advance::PendingProviderCutoff) => {}
            Some(Advance::OpaqueReturn) | None => inspect_suffix(&path),
        }
    }
    if unproved.is_none() {
        if let Some(failure) = super::lock_order::check_execution_order(
            module,
            entry,
            boundary,
            bailed_out || paused.is_some(),
            bailed_out && paused.is_none(),
            scope == ProgressScope::OpenInterface,
            serial,
        ) {
            return Some(failure);
        }
        if paused.is_none()
            && let Some((machine, operation)) = bailed_spin_site
        {
            return Some(PrivateWaitFailure {
                machine,
                operation,
                cause: ProgressFailure::Unproved,
            });
        }
    }
    unproved
}

fn entry_wait(
    wait: &super::SpinWait,
    bindings: &Bindings<'_>,
    memory: &mut Storage,
    requirements: &[semantic_vocabulary::Proposition],
    scope: ProgressScope,
) -> Result<(), ProgressFailure> {
    let machine = bindings.machine;
    let arguments: Vec<_> = machine
        .structural_parameters
        .iter()
        .map(|formal| terminal_psi::StructuralArgument::whole(formal.place, formal.access))
        .collect();
    wait::apply(
        wait,
        bindings,
        memory,
        &arguments,
        |index| Some(machine.parameters.get(index)?.id),
        requirements,
        scope,
    )
}

fn machine_reaches_async_registrar(
    module: &TerminalModule,
    entry: semantic_vocabulary::MachineId,
    boundary: BoundaryResolver<'_>,
) -> bool {
    if module.interfaces.callback_applications.is_empty() {
        return false;
    }
    let mut registrars = arena::IdSet::<semantic_vocabulary::MachineId>::new();
    for app in &module.interfaces.callback_applications {
        registrars.insert(app.registrar_machine);
    }
    let mut visited = arena::IdSet::<semantic_vocabulary::MachineId>::new();
    let mut stack = vec![entry];
    while let Some(id) = stack.pop() {
        if !visited.insert(id) {
            continue;
        }
        if registrars.contains(id) {
            return true;
        }
        let Some(machine) = module.machine(id) else {
            continue;
        };
        for block in &machine.blocks {
            for op in &block.operations {
                if let Some(call) = op.declared_invocation()
                    && let Some(SelectedCall::Local(callee)) =
                        SelectedCall::resolve(call.callee, boundary)
                    && !visited.contains(callee)
                {
                    stack.push(callee);
                }
            }
            if let Some((_, call)) = block.terminator.declared_invocation()
                && let Some(SelectedCall::Local(callee)) =
                    SelectedCall::resolve(call.callee, boundary)
                && !visited.contains(callee)
            {
                stack.push(callee);
            }
        }
    }
    false
}

/// Returns the entry structural parameter indices of `entry` that are
/// definitely shared with an asynchronous mutating callback boundary along
/// every normal or opaque exit path from `entry`.
pub(super) fn definite_async_callback_params(
    module: &TerminalModule,
    entry: semantic_vocabulary::MachineId,
    boundary: BoundaryResolver<'_>,
    summaries: &mut Summaries,
    scope: ProgressScope,
) -> Vec<usize> {
    // Cap symbolic steps so a complex registrar helper fails closed (empty set)
    // instead of blowing up the caller's worklist.
    const MAX_STEPS: usize = 512;
    if scope != ProgressScope::Executable {
        return Vec::new();
    }
    let Some(callee) = module.machine(entry) else {
        return Vec::new();
    };
    if callee.structural_parameters.is_empty()
        || !machine_reaches_async_registrar(module, entry, boundary)
    {
        return Vec::new();
    }
    let mut root_bindings = Bindings::entry(module, callee);
    if crate::inhabitation::predicates_are_false_with(&callee.requires, |value| {
        root_bindings.fact(&value)?.known_integer()
    }) {
        return Vec::new();
    }
    let mut memory = Storage::default();
    let mut param_locs = Vec::with_capacity(callee.structural_parameters.len());
    for parameter in &callee.structural_parameters {
        let home = memory.allocate(storage::Stored::INCOMING);
        param_locs.push(home.clone());
        root_bindings.places.insert(parameter.place, home);
    }
    let Some(entry_frame) = Frame::enter(callee, root_bindings, Destination::Unit) else {
        return Vec::new();
    };
    let computed = computed::Invocations::new(entry);
    let mut paths = Frontier::default();
    let _ = paths.queue(Execution {
        stack: vec![Rc::new(entry_frame)],
        memory,
        coverage: Default::default(),
    });
    let mut common: Option<Vec<(usize, Vec<terminal_psi::StructuralPathSegment>)>> = None;
    let mut serial = true;
    let mut steps = 0;
    while let Some(mut path) = paths.next() {
        steps += 1;
        if steps > MAX_STEPS {
            return Vec::new();
        }
        let prev_pos = path
            .stack
            .last()
            .map(|frame| (frame.machine.id, frame.block.id, frame.position));
        match advance(
            module,
            boundary,
            summaries,
            &computed,
            &mut path,
            &mut serial,
            &callee.requires,
            scope,
            false,
        ) {
            Some(Advance::Continue) => {
                if paths.queue(path).is_err() {
                    return Vec::new();
                }
            }
            Some(Advance::Fork(arms)) => {
                let mut overflow = false;
                path.fork(&arms, |arm| {
                    if paths.queue(arm).is_err() {
                        overflow = true;
                    }
                });
                if overflow {
                    return Vec::new();
                }
            }
            Some(Advance::Terminated | Advance::PendingProviderCutoff) => {}
            Some(Advance::Blocked(_)) => return Vec::new(),
            Some(Advance::OpaqueReturn)
                if path.stack.last().is_some_and(|frame| {
                    Some((frame.machine.id, frame.block.id, frame.position)) != prev_pos
                }) =>
            {
                // An opaque call (such as `pthread_attr_init` before `pthread_create`)
                // returns unknown values but does not rebind formal parameter places.
                // Forget mutable cell values and keep stepping so unconditional
                // downstream async registrations on every normal return path are seen.
                path.memory.forget_storage();
                if let Some(frame) = path.stack.last_mut() {
                    let frame = Rc::make_mut(frame);
                    if let Some(op) = frame
                        .position
                        .checked_sub(1)
                        .and_then(|idx| frame.block.operations.get(idx))
                    {
                        if let Some(result) = op.result.as_scalar() {
                            frame.bindings.bind_fact(
                                result.id,
                                path.memory.observation(result.scalar_type, false),
                            );
                        } else if let Some(result) = op.result.structural() {
                            let home = path.memory.allocate(storage::Stored::Unknown);
                            frame.bindings.places.insert(result.place, home);
                        }
                    }
                }
                if paths.queue(path).is_err() {
                    return Vec::new();
                }
            }
            Some(Advance::OpaqueReturn) | None => {
                let shared = path.memory.async_shared_allocations.as_ref();
                match &mut common {
                    None => common = Some(shared.clone()),
                    Some(existing) => existing.retain(|id| shared.contains(id)),
                }
                if common.as_ref().is_some_and(Vec::is_empty) {
                    return Vec::new();
                }
            }
        }
    }
    let Some(common) = common else {
        return Vec::new();
    };
    param_locs
        .iter()
        .enumerate()
        .filter_map(|(idx, loc)| loc.is_async_shared(&common).then_some(idx))
        .collect()
}

enum Advance {
    Continue,                                 // Path made a step; re-queue on the frontier.
    Terminated, // Path ended in a crash, empty elimination, or non-returning boundary.
    PendingProviderCutoff, // Hit recursion under a pending-provider condition; defer to provider selection.
    OpaqueReturn,          // Cannot model the return precisely; fall back to suffix checking.
    Fork(std::borrow::Cow<'static, [usize]>), // Split into the listed branch or dispatch arm indices.
    Blocked(PrivateWaitFailure),              // A wait failed to prove progress on this path.
}

fn advance<'m>(
    module: &'m TerminalModule,
    boundary: BoundaryResolver<'_>,
    summaries: &mut Summaries,
    computed: &computed::Invocations,
    path: &mut Execution<'m>,
    serial: &mut bool,
    requirements: &[semantic_vocabulary::Proposition],
    scope: ProgressScope,
    from_readiness: bool,
) -> Option<Advance> {
    // On a partial-coverage path (after an opaque or may-block call), a wait
    // that looks deadlocked may be unreachable or altered, so downgrade it to Unproved.
    let certain = path.certain();
    let blocked = |machine, operation, cause| {
        let cause = if !certain && cause == ProgressFailure::Deadlock {
            ProgressFailure::Unproved
        } else {
            cause
        };
        Advance::Blocked(PrivateWaitFailure {
            machine,
            operation,
            cause,
        })
    };
    let memory = &mut path.memory;
    let stack = &mut path.stack;
    while let Some(frame) = stack.last_mut() {
        let frame = Rc::make_mut(frame);
        if frame.block.id == frame.machine.entry
            && frame.position == 0
            && let Some((operation, wait)) = summaries.leading_retry(module, frame.machine)
            && let Err(cause) = entry_wait(wait, &frame.bindings, memory, requirements, scope)
        {
            return Some(blocked(frame.machine.id, *operation, cause));
        }
        if let Some(op) = frame.block.operations.get(frame.position) {
            let declared = op.declared_invocation();
            if let Some(call) = &declared
                && let terminal_psi::TargetMachineCallable::Boundary(boundary) = call.callee
                && let Some(row) = module.boundary_machine(boundary)
                && let Some(transfer) = owned_steps::transfer(module, row, call, op, frame, memory)
            {
                match transfer {
                    Ok(owned_steps::Transfer::Enter(child)) => {
                        if stack
                            .iter()
                            .any(|active| active.machine.id == child.machine.id)
                        {
                            return Some(blocked(
                                child.machine.id,
                                op.id,
                                ProgressFailure::Unproved,
                            ));
                        }
                        stack.push(child);
                    }
                    Ok(owned_steps::Transfer::Continue) => {}
                    Ok(owned_steps::Transfer::Split) => {
                        return Some(Advance::Fork(std::borrow::Cow::Borrowed(&[0, 1])));
                    }
                    Err(cause) => return Some(blocked(frame.machine.id, op.id, cause)),
                }
                return Some(Advance::Continue);
            }
            // A call through an unmodeled boundary can hand off execution.
            // Keep the cross-worker checks whenever its behavior is unresolved.
            if declared.as_ref().is_some_and(|call| {
                matches!(
                    call.callee,
                    terminal_psi::TargetMachineCallable::Boundary(_)
                )
            }) {
                *serial = false;
            }
            let (selected, arguments, structural_arguments) = if let Some(call) = &declared {
                (
                    SelectedCall::resolve(call.callee, boundary),
                    call.arguments,
                    call.structural_arguments,
                )
            } else if let Some(call) = op.kind.callable_invocation() {
                let callee = match computed.selected_at(module, boundary, frame, op.id, &call) {
                    Some(computed::Dispatch::Machine(id)) => id,
                    Some(computed::Dispatch::Fork(count)) => {
                        return Some(Advance::Fork((0..count).collect::<Vec<_>>().into()));
                    }
                    // The unknown call may obscure the inputs to a later wait.
                    // Include this site when checking the unfinished path.
                    None => return Some(Advance::OpaqueReturn),
                };
                (
                    Some(SelectedCall::Local(callee)),
                    call.arguments,
                    call.structural_arguments,
                )
            } else {
                frame.step(module, op, memory)?;
                frame.position += 1;
                continue;
            };
            let apply_wait = |wait: &super::spin::SpinWait, memory: &mut Storage| {
                if wait.all_subjects_shared(|param_idx| {
                    structural_arguments.get(param_idx).is_some_and(|arg| {
                        arg.access != terminal_psi::StructuralAccess::Owned
                            && !arg.path.iter().any(|seg| {
                                matches!(seg, terminal_psi::StructuralPathSegment::Referent)
                            })
                            && (frame
                                .is_place_async_shared(arg.place, &memory.async_shared_allocations)
                                || memory
                                    .locate(&frame.bindings, arg.place, &arg.path)
                                    .or_else(|| frame.locate_forgotten(arg))
                                    .is_some_and(|loc| {
                                        loc.is_async_shared(&memory.async_shared_allocations)
                                    }))
                    })
                }) {
                    for arg in structural_arguments {
                        if arg.access != terminal_psi::StructuralAccess::Owned
                            && let Some(loc) = memory.locate(&frame.bindings, arg.place, &arg.path)
                        {
                            memory.set(&loc, storage::Stored::Unknown);
                        }
                    }
                    return Ok(());
                }
                wait::apply(
                    wait,
                    &frame.bindings,
                    memory,
                    structural_arguments,
                    |index| arguments.get(index).copied(),
                    requirements,
                    scope,
                )
            };
            let progress = match selected {
                Some(SelectedCall::Local(id)) => {
                    if let Some(summary) = summaries.get(module, id, boundary) {
                        apply_wait(&summary, memory)
                    } else {
                        let callee = module.machine(id)?;
                        let args = frame.bindings.arguments(
                            memory,
                            &callee.parameters,
                            &callee.structural_parameters,
                            ScalarArguments::Values(arguments),
                            structural_arguments,
                        )?;
                        let return_to = Destination::of(op);
                        let mut child = Frame::enter(callee, args, return_to)?;
                        child.propagate_call_sharing(
                            frame,
                            structural_arguments,
                            &memory.async_shared_allocations,
                        );
                        // Only callees proved to terminate may recurse here; 256 caps
                        // symbolic unrolling so deep recursion falls back to suffix checking.
                        let allow_bounded_recursion = callee.contract.termination
                            == semantic_vocabulary::Termination::Terminates
                            && stack.len() < 256;
                        if !allow_bounded_recursion
                            && stack.iter().any(|active| active.machine.id == id)
                        {
                            return (!from_readiness && memory.conditions.awaits_provider())
                                .then_some(Advance::PendingProviderCutoff);
                        }
                        Rc::make_mut(stack.last_mut()?).position += 1;
                        stack.push(Rc::new(child));
                        continue;
                    }
                }
                Some(SelectedCall::ImportedWait(wait)) => apply_wait(&wait, memory),
                Some(SelectedCall::ImportedEffects(effects, _)) => {
                    let result = effects.apply(
                        memory,
                        &frame.bindings,
                        structural_arguments,
                        |index| arguments.get(index).copied(),
                        requirements,
                        scope,
                    );
                    let Some(result) = result else {
                        if from_readiness && effects.requires_progress() {
                            return Some(blocked(
                                frame.machine.id,
                                op.id,
                                ProgressFailure::UnprovedImport,
                            ));
                        }
                        frame.position += 1;
                        return Some(Advance::OpaqueReturn);
                    };
                    if result.is_ok()
                        && effects
                            .bind_result(op, structural_arguments, &mut frame.bindings, memory)
                            .is_none()
                    {
                        frame.position += 1;
                        return Some(Advance::OpaqueReturn);
                    }
                    result.map(|returned| {
                        if let Some(dest) = op.result.as_scalar() {
                            let value = returned
                                .filter(|fact| fact.ty() == dest.scalar_type)
                                .unwrap_or_else(|| memory.observation(dest.scalar_type, false));
                            frame.bindings.bind_fact(dest.id, value);
                        }
                    })
                }
                None | Some(SelectedCall::PendingProvider) => {
                    let call = declared.as_ref()?;
                    let terminal_psi::TargetMachineCallable::Boundary(slot) = call.callee else {
                        return None;
                    };
                    let mut marked_async = false;
                    for (_, arg_indices) in super::async_workers::async_mutating_callback_args(
                        module,
                        frame.machine.id,
                        op.id,
                        slot,
                        call.structural_arguments,
                        boundary,
                    ) {
                        for idx in arg_indices {
                            if let Some(arg) = call.structural_arguments.get(idx) {
                                let located = memory
                                    .locate(&frame.bindings, arg.place, &arg.path)
                                    .or_else(|| frame.locate_forgotten(arg));
                                if let Some(loc) = located {
                                    memory.mark_async_shared(&loc);
                                    marked_async = true;
                                }
                            }
                        }
                    }
                    let frame = if marked_async {
                        let shared_allocs = &memory.async_shared_allocations;
                        for active in stack.iter_mut() {
                            Rc::make_mut(active).promote_forgotten_async_shared(shared_allocs);
                        }
                        Rc::make_mut(stack.last_mut()?)
                    } else {
                        frame
                    };
                    let row = module.boundary_machine(slot)?;
                    if row.completion != semantic_vocabulary::BoundaryCompletion::NormalReturn {
                        return Some(Advance::Terminated);
                    }
                    let pending = selected.is_some();
                    match row.declaration.as_ref().map(|contract| contract.execution) {
                        Some(terminal_psi::CheckedBoundaryExecution::RunSlice(_)) => {
                            frame.position += 1;
                            if let Some(result) = op.result.structural() {
                                let backing = call
                                    .structural_arguments
                                    .first()
                                    .and_then(|arg| {
                                        memory
                                            .locate(&frame.bindings, arg.place, &arg.path)
                                            .or_else(|| frame.locate_forgotten(arg))
                                    })
                                    .unwrap_or_else(|| memory.allocate(storage::Stored::Unknown));
                                let view = memory.allocate(storage::Stored::View(
                                    storage::Views::new(backing, 0..u64::MAX),
                                ));
                                frame.bindings.places.insert(result.place, view);
                            }
                            return Some(Advance::Continue);
                        }
                        Some(
                            terminal_psi::CheckedBoundaryExecution::ZeroedRun { .. }
                            | terminal_psi::CheckedBoundaryExecution::ByteRun(_),
                        ) => {
                            frame.position += 1;
                            if let Some(result) = op.result.structural() {
                                frame.bindings.places.insert(
                                    result.place,
                                    memory.allocate(storage::Stored::Unknown),
                                );
                            }
                            return Some(Advance::Continue);
                        }
                        _ => {}
                    }
                    let transfer = opaque_calls::normal_return(
                        module,
                        row,
                        op,
                        call,
                        &frame.bindings,
                        memory,
                        pending,
                    );
                    frame.position += 1;
                    match transfer {
                        None if !pending && scope == ProgressScope::Executable => {
                            return Some(Advance::OpaqueReturn);
                        }
                        None => return None,
                        Some(opaque_calls::NormalReturn::UnknownServiceEffects) => {
                            if scope != ProgressScope::Executable {
                                return None;
                            }
                            if from_readiness {
                                return Some(Advance::OpaqueReturn);
                            }
                            // The provider may have reached storage through another service.
                            // Only newly established storage can prove a wait after it returns.
                            for active in stack.iter_mut() {
                                Rc::make_mut(active).forget_storage(memory);
                            }
                            memory.forget_storage();
                            path.coverage = control::Coverage::Partial;
                        }
                        Some(opaque_calls::NormalReturn::MayBlock) => {
                            path.coverage = control::Coverage::Partial
                        }
                        Some(opaque_calls::NormalReturn::Guaranteed) => {}
                    }
                    let frame = Rc::make_mut(stack.last_mut()?);
                    if let Some(result) = op.result.as_scalar() {
                        frame
                            .bindings
                            .bind_fact(result.id, memory.observation(result.scalar_type, pending));
                    } else if let Some(result) = op.result.structural() {
                        let home = if pending
                            && row
                                .result_lifetimes
                                .as_deref()
                                .is_some_and(|groups| !groups.is_empty())
                        {
                            opaque_calls::bind_pending_result(row, call, &frame.bindings, memory)?
                        } else {
                            // The caller receives a fresh value. Its tag and fields
                            // are unknown, and its checked type carries no borrowed storage.
                            memory.allocate(storage::Stored::Unknown)
                        };
                        frame.bindings.places.insert(result.place, home);
                    }
                    return Some(Advance::Continue);
                }
                Some(SelectedCall::ImportedLockOrder(_)) => {
                    frame.position += 1;
                    return Some(Advance::OpaqueReturn);
                }
                Some(SelectedCall::UnresolvedImport) => Err(ProgressFailure::UnprovedImport),
            };
            if let Err(cause) = progress {
                if cause == ProgressFailure::Unproved
                    && memory.after_opaque_return
                    && structural_arguments.iter().any(|arg| {
                        memory
                            .locate(&frame.bindings, arg.place, &arg.path)
                            .is_none()
                    })
                {
                    return Some(Advance::OpaqueReturn);
                }
                return Some(blocked(frame.machine.id, op.id, cause));
            }
            frame.position += 1;
            continue;
        }
        if let Some(call) = frame.block.terminator.module_invocation() {
            let callee = module.machine(call.callee)?;
            let arguments = frame.bindings.arguments(
                memory,
                &callee.parameters,
                &callee.structural_parameters,
                ScalarArguments::Values(call.arguments),
                call.structural_arguments,
            )?;
            let mut child = Frame::enter(callee, arguments, Destination::NoReturn)?;
            child.propagate_call_sharing(
                frame,
                call.structural_arguments,
                &memory.async_shared_allocations,
            );
            let allow_bounded_recursion = callee.contract.termination
                == semantic_vocabulary::Termination::Terminates
                && stack.len() < 256;
            if !allow_bounded_recursion && stack.iter().any(|active| active.machine.id == callee.id)
            {
                return (!from_readiness && memory.conditions.awaits_provider())
                    .then_some(Advance::PendingProviderCutoff);
            }
            // This terminator has no normal continuation in the caller.
            stack.push(Rc::new(child));
            continue;
        }
        if matches!(
            frame.block.terminator,
            Terminator::Crash { .. } | Terminator::EliminateEmpty { .. }
        ) || (from_readiness
            && matches!(
                frame.block.terminator,
                Terminator::ExternalCompletion {
                    kind: semantic_vocabulary::ExternalCompletionKind::ProcessExit,
                    ..
                }
            ))
        {
            return Some(Advance::Terminated);
        }
        let cleanup = match successor::prepare(module, frame, memory)? {
            successor::Selection::Fork(arms) => return Some(Advance::Fork(arms)),
            successor::Selection::Ready(actions) => actions,
        };
        if let Some(action) = cleanup.get(frame.cleanup_cursor) {
            frame.cleanup_cursor += 1;
            if let TerminalAffineCleanupAction::InvokeOwned(invocation) = action {
                let callee = module.machine(invocation.cleanup_machine)?;
                let args = frame.bindings.arguments(
                    memory,
                    &callee.parameters,
                    &callee.structural_parameters,
                    ScalarArguments::Values(&[]),
                    std::slice::from_ref(&invocation.subject),
                )?;
                let mut child = Frame::enter(callee, args, Destination::Unit)?;
                child.propagate_call_sharing(
                    frame,
                    std::slice::from_ref(&invocation.subject),
                    &memory.async_shared_allocations,
                );
                if stack.iter().any(|active| active.machine.id == callee.id) {
                    return None;
                }
                stack.push(Rc::new(child));
            }
            continue;
        }
        if frame.arrival.is_some() {
            frame.arrive(certain)?;
            return Some(Advance::Continue);
        }
        let frame = stack.pop()?;
        if let Some(caller) = stack.last_mut() {
            match (frame.return_to, &frame.block.terminator) {
                (
                    Destination::Step {
                        place,
                        returned,
                        value,
                    },
                    term,
                ) => {
                    let output = match term {
                        Terminator::ReturnUnit { .. } => storage::Stored::Unknown,
                        Terminator::Return { value, .. } => frame.bindings.contents(value),
                        Terminator::ReturnStructural { source, .. } => {
                            memory.get(frame.bindings.places.get(source)?)
                        }
                        _ => return None,
                    };
                    let root = caller.bindings.places.get(&place)?;
                    let field = memory.project(
                        root.clone(),
                        &[
                            terminal_psi::StructuralPathSegment::Case(returned),
                            terminal_psi::StructuralPathSegment::Field(value),
                        ],
                    )?;
                    memory.set(&field, output);
                }
                (Destination::Unit, Terminator::ReturnUnit { .. }) => {}
                (Destination::Scalar(dest), Terminator::Return { value, .. }) => {
                    let mut bound_value = frame.bindings.values.get(value).cloned();
                    if let Some((ty, min, max)) = ensured_unsigned_bounds(frame.machine)
                        && min <= max
                    {
                        let refined = match bound_value {
                            Some(storage::Stored::Scalar(ScalarFact::BoundedUnsigned {
                                occurrence,
                                scalar_type,
                                min: prev_min,
                                max: prev_max,
                            })) if scalar_type == ty => {
                                let lo = prev_min.max(min);
                                let hi = prev_max.min(max);
                                (lo <= hi).then_some(storage::Stored::Scalar(
                                    ScalarFact::BoundedUnsigned {
                                        occurrence,
                                        scalar_type,
                                        min: lo,
                                        max: hi,
                                    },
                                ))
                            }
                            Some(storage::Stored::Scalar(ScalarFact::Observation {
                                occurrence,
                                scalar_type,
                                ..
                            })) if scalar_type == ty => {
                                Some(storage::Stored::Scalar(ScalarFact::BoundedUnsigned {
                                    occurrence,
                                    scalar_type: ty,
                                    min,
                                    max,
                                }))
                            }
                            None | Some(storage::Stored::Unknown) => {
                                Some(storage::Stored::Scalar(ScalarFact::BoundedUnsigned {
                                    occurrence: memory.fresh_identity(),
                                    scalar_type: ty,
                                    min,
                                    max,
                                }))
                            }
                            _ => None,
                        };
                        if let Some(refined) = refined {
                            bound_value = Some(refined);
                        }
                    }
                    if let Some(value) = bound_value {
                        Rc::make_mut(caller).bindings.values.insert(dest, value);
                    }
                }
                (Destination::Structural(dest), Terminator::ReturnStructural { source, .. }) => {
                    let location = frame.bindings.places.get(source)?;
                    let returned = memory.allocate(memory.get(location));
                    Rc::make_mut(caller).bindings.places.insert(dest, returned);
                }
                _ => return None,
            }
            return Some(Advance::Continue);
        }
    }
    None
}

fn ensured_unsigned_bounds(
    machine: &terminal_psi::TerminalMachine,
) -> Option<(semantic_vocabulary::ScalarType, u64, u64)> {
    if machine.ensures.is_empty() {
        return None;
    }
    let result_decl = machine.result.scalar()?;
    let semantic_vocabulary::ScalarType::Integer(int_ty) = result_decl.scalar_type else {
        return None;
    };
    if int_ty.sign() != semantic_vocabulary::IntegerSign::Unsigned || int_ty.bits() != Some(64) {
        return None;
    }
    let mut min: u64 = 0;
    let mut max: u64 = u64::MAX;
    let mut pending: Vec<&semantic_vocabulary::Proposition> =
        machine.ensures.iter().map(|c| &c.proposition).collect();
    let is_result = |term: &semantic_vocabulary::ScalarTerm| matches!(term, semantic_vocabulary::ScalarTerm::Value { id, .. } if *id == result_decl.id);
    let known_u64 = |term: &semantic_vocabulary::ScalarTerm| -> Option<u64> {
        let (_, semantic_vocabulary::IntegerValue::Unsigned(v)) =
            crate::inhabitation::known_scalar_value_with(term, |_| None)?
        else {
            return None;
        };
        u64::try_from(v).ok()
    };
    while let Some(prop) = pending.pop() {
        match prop {
            semantic_vocabulary::Proposition::Conjunction(clauses) => pending.extend(clauses),
            semantic_vocabulary::Proposition::Equal(a, b) => {
                if is_result(a)
                    && let Some(v) = known_u64(b)
                {
                    min = min.max(v);
                    max = max.min(v);
                } else if is_result(b)
                    && let Some(v) = known_u64(a)
                {
                    min = min.max(v);
                    max = max.min(v);
                }
            }
            semantic_vocabulary::Proposition::LessThan(a, b) => {
                if is_result(a)
                    && let Some(v) = known_u64(b)
                    && let Some(upper) = v.checked_sub(1)
                {
                    max = max.min(upper);
                } else if is_result(b)
                    && let Some(v) = known_u64(a)
                    && let Some(lower) = v.checked_add(1)
                {
                    min = min.max(lower);
                }
            }
            semantic_vocabulary::Proposition::LessOrEqual(a, b) => {
                if is_result(a)
                    && let Some(v) = known_u64(b)
                {
                    max = max.min(v);
                } else if is_result(b)
                    && let Some(v) = known_u64(a)
                {
                    min = min.max(v);
                }
            }
            _ => {}
        }
    }
    (min > 0 || max < u64::MAX).then_some((result_decl.scalar_type, min, max))
}
