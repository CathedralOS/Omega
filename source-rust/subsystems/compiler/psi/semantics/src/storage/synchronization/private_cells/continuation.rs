// Scan the unfinished call-stack suffix after exact storage facts are lost to
// locate any remaining unproved waits, cycles, or import obligations.

use super::super::facts::Facts;
use super::super::progress::{PrivateWaitFailure, ProgressFailure, ProgressScope};
use super::super::selected::{BoundaryResolver, SelectedCall, Summaries};
use super::super::spin::AtomicCycleStatus;

use super::activation::Frame;
use semantic_vocabulary::{BlockId, MachineId, PlaceId};
use terminal_psi::{
    StructuralArgument, TargetMachineCallable, TerminalAffineCleanupAction, TerminalModule,
    Terminator,
};

type Suffix = (MachineId, BlockId, usize);
type SharedPlaces = Facts<PlaceId, ()>;

// A wait before an offset was never checked with the assumptions at that
// offset. Only intersect facts from visits that scan the very same suffix;
// re-scan only when the shared-place set shrinks, since a weaker sharing
// assumption can expose waits that an earlier visit excused.
fn needs_scan(
    visited: &mut Facts<Suffix, SharedPlaces>,
    suffix: Suffix,
    shared: &mut SharedPlaces,
) -> bool {
    if let Some(previous) = visited.get_mut(&suffix) {
        if previous
            .entries()
            .all(|(place, _)| shared.get(place).is_some())
        {
            return false;
        }
        previous.retain(|place, _| shared.get(place).is_some());
        *shared = previous.clone();
    } else {
        visited.insert(suffix, shared.clone());
    }
    true
}

pub(super) fn unproved(
    module: &TerminalModule,
    frames: &[std::rc::Rc<Frame<'_>>],
    boundary: BoundaryResolver<'_>,
    computed: &super::computed::Invocations,
    summaries: &mut Summaries,
    imported_obligations: bool,
    from_readiness: bool,
    async_shared_allocations: &[(usize, Vec<terminal_psi::StructuralPathSegment>)],
    scope: ProgressScope,
) -> Option<PrivateWaitFailure> {
    let mut pending: Vec<(
        MachineId,
        semantic_vocabulary::BlockId,
        usize,
        Facts<PlaceId, ()>,
    )> = frames
        .iter()
        .map(|frame| {
            let mut shared_places = Facts::default();
            for &place in &frame.async_shared_places {
                shared_places.insert(place, ());
            }
            for (place, location) in frame.bindings.places.entries() {
                if location.is_async_shared(async_shared_allocations)
                    || (scope == ProgressScope::OpenInterface && location.only_shared_inputs())
                {
                    shared_places.insert(*place, ());
                }
            }
            (
                frame.machine.id,
                frame.block.id,
                frame.position,
                shared_places,
            )
        })
        .collect();
    let mut visited = Facts::default();
    let mut definite_async_by_machine: Facts<MachineId, Vec<usize>> = Facts::default();
    let mut whole_parents_by_machine: Facts<MachineId, WholeParents> = Facts::default();
    // If an opaque return interrupted an active callee before it returned to its
    // caller, the caller's suffix (`caller.position`) is only reached after that
    // callee returns normally. Propagate any definite async-shared parameters of
    // the active callee into the caller's post-call `shared_places`.
    for index in 0..frames.len().saturating_sub(1) {
        let caller = &frames[index];
        let callee = &frames[index + 1];
        if callee.machine.id == caller.machine.id {
            continue;
        }
        let Some(call_op) = caller
            .position
            .checked_sub(1)
            .and_then(|pos| caller.block.operations.get(pos))
        else {
            continue;
        };
        let Some(call) = call_op.declared_invocation() else {
            continue;
        };
        if !matches!(
            SelectedCall::resolve(call.callee, boundary),
            Some(SelectedCall::Local(id)) if id == callee.machine.id
        ) {
            continue;
        }
        let definite =
            if let Some(known) = definite_async_by_machine.get(&callee.machine.id).cloned() {
                known
            } else {
                let mut sub_summaries = Summaries::default();
                let computed_params = super::definite_async_callback_params(
                    module,
                    callee.machine.id,
                    boundary,
                    &mut sub_summaries,
                    scope,
                );
                definite_async_by_machine.insert(callee.machine.id, computed_params.clone());
                computed_params
            };
        if !definite.is_empty() {
            let parents = whole_parents_by_machine
                .get_or_insert_with(caller.machine.id, || build_whole_parents(caller.machine));
            for &param_idx in &definite {
                if let Some(arg) = call
                    .structural_arguments
                    .get(param_idx)
                    .and_then(whole_borrow)
                {
                    mark_with_whole_parents(arg, parents, &mut pending[index].3);
                }
            }
        }
    }
    while let Some((machine_id, block_id, first, mut shared_places)) = pending.pop() {
        if !needs_scan(
            &mut visited,
            (machine_id, block_id, first),
            &mut shared_places,
        ) {
            continue;
        }
        let machine = module.machine(machine_id)?;
        let block = machine.block(&block_id)?;
        // Only a whole alias inherits the sharing fact.
        propagate_block_shared(block, &mut shared_places);
        if let Some((site, wait)) = summaries.leading_retry(module, machine)
            && block.operations.iter().skip(first).any(|op| op.id == *site)
            && (from_readiness
                || (!wait.all_subjects_shared(|param_idx| {
                    machine
                        .structural_parameters
                        .get(param_idx)
                        .is_some_and(|formal| shared_places.get(&formal.place).is_some())
                }) && wait.can_block_without_inputs()))
        {
            return Some(PrivateWaitFailure {
                machine: machine_id,
                operation: *site,
                cause: ProgressFailure::UnprovedContinuation,
            });
        }
        let mut enter =
            |callee: MachineId, args: &[StructuralArgument], shared: &Facts<PlaceId, ()>| {
                if let Some(body) = module.machine(callee) {
                    let mut callee_shared = Facts::default();
                    for (formal, arg) in body.structural_parameters.iter().zip(args) {
                        if shared_borrow(arg, shared) {
                            callee_shared.insert(formal.place, ());
                        }
                    }
                    pending.push((body.id, body.entry, 0, callee_shared));
                }
            };
        let mut visit = |id: MachineId,
                         site: semantic_vocabulary::OperationId,
                         args: &[StructuralArgument],
                         shared: &Facts<PlaceId, ()>| {
            if let Some(wait) = summaries.get(module, id, boundary) {
                let all_shared = wait.all_subjects_shared(|param_idx| {
                    args.get(param_idx)
                        .is_some_and(|arg| shared_borrow(arg, shared))
                });
                return (from_readiness || (!all_shared && wait.can_block_without_inputs()))
                    .then_some(PrivateWaitFailure {
                        machine: machine_id,
                        operation: site,
                        cause: ProgressFailure::UnprovedContinuation,
                    });
            }
            if let Some(body) = module.machine(id) {
                match super::super::spin::atomic_dependent_cycle_status(module, body, boundary) {
                    AtomicCycleStatus::None => {}
                    AtomicCycleStatus::PrivateOrUnresolved => {
                        return Some(PrivateWaitFailure {
                            machine: machine_id,
                            operation: site,
                            cause: ProgressFailure::UnprovedContinuation,
                        });
                    }
                    AtomicCycleStatus::SharedParameters(params) => {
                        let all_shared = params.iter().all(|&param_idx| {
                            args.get(param_idx)
                                .is_some_and(|arg| shared_borrow(arg, shared))
                        });
                        if !all_shared {
                            return Some(PrivateWaitFailure {
                                machine: machine_id,
                                operation: site,
                                cause: ProgressFailure::UnprovedContinuation,
                            });
                        }
                    }
                }
            }
            enter(id, args, shared);
            None
        };
        for op in block.operations.iter().skip(first) {
            if let Some(call) = op.kind.callable_invocation() {
                let targets = computed.site(module, boundary, machine_id, op.id);
                if let Some(row) = targets
                    && let Some(failure) = row
                        .selected_machines
                        .iter()
                        .find_map(|&id| visit(id, op.id, call.structural_arguments, &shared_places))
                {
                    return Some(failure);
                }
                if (imported_obligations || from_readiness)
                    && !targets.is_some_and(|row| row.targets_are_resolved())
                {
                    let envelope = module
                        .execution
                        .callables
                        .contract(call.contract)
                        .map(|c| &c.envelope);
                    if from_readiness
                        || envelope.is_none_or(|e| {
                            !e.invocations.is_empty() || !e.service_reach.is_empty()
                        })
                    {
                        return Some(PrivateWaitFailure {
                            machine: machine_id,
                            operation: op.id,
                            cause: ProgressFailure::UnprovedImport,
                        });
                    }
                }
                continue;
            }
            let Some(call) = op.declared_invocation() else {
                continue;
            };
            // Losing a caller's storage before a step also loses the proof that
            // its worker can finish. A later prepared worker cannot supply it.
            if let TargetMachineCallable::Boundary(id) = call.callee
                && let Some(row) = module.boundary_machine(id)
                && super::owned_steps::is_step(row)
            {
                use crate::calls::owned_activation::{preparation_for, step_shape};
                let selected =
                    preparation_for(module, row).and_then(|origin| step_shape(module, row, origin));
                let Ok(step) = selected else {
                    return Some(PrivateWaitFailure {
                        machine: machine_id,
                        operation: op.id,
                        cause: ProgressFailure::UnprovedContinuation,
                    });
                };
                // The step receives an owner, not the worker's original
                // captured argument. No alias can be recovered from it.
                if let Some(failure) =
                    visit(step.selected.entry_machine, op.id, &[], &shared_places)
                {
                    return Some(failure);
                }
                continue;
            }
            match SelectedCall::resolve(call.callee, boundary) {
                Some(call_resolved) if call_resolved.owes_import_progress() => {
                    return Some(PrivateWaitFailure {
                        machine: machine.id,
                        operation: op.id,
                        cause: ProgressFailure::UnprovedImport,
                    });
                }
                Some(SelectedCall::Local(id)) => {
                    // A worker started inside a call can justify sharing
                    // after it returns, never on entry to that same call.
                    if let Some(failure) =
                        visit(id, op.id, call.structural_arguments, &shared_places)
                    {
                        return Some(failure);
                    }
                    if id != machine_id {
                        let definite =
                            if let Some(known) = definite_async_by_machine.get(&id).cloned() {
                                known
                            } else {
                                let mut sub_summaries = Summaries::default();
                                let computed_params = super::definite_async_callback_params(
                                    module,
                                    id,
                                    boundary,
                                    &mut sub_summaries,
                                    scope,
                                );
                                definite_async_by_machine.insert(id, computed_params.clone());
                                computed_params
                            };
                        if !definite.is_empty() {
                            let parents = whole_parents_by_machine
                                .get_or_insert_with(machine_id, || build_whole_parents(machine));
                            let mut marked = false;
                            for &param_idx in definite.iter() {
                                if let Some(arg) = call
                                    .structural_arguments
                                    .get(param_idx)
                                    .and_then(whole_borrow)
                                {
                                    mark_with_whole_parents(arg, parents, &mut shared_places);
                                    marked = true;
                                }
                            }
                            if marked {
                                propagate_block_shared(block, &mut shared_places);
                            }
                        }
                    }
                }
                None | Some(SelectedCall::PendingProvider) => {
                    if let TargetMachineCallable::Boundary(slot) = call.callee {
                        let async_args = super::super::async_workers::async_mutating_callback_args(
                            module,
                            machine_id,
                            op.id,
                            slot,
                            call.structural_arguments,
                            boundary,
                        );
                        if !async_args.is_empty() {
                            let parents = whole_parents_by_machine
                                .get_or_insert_with(machine_id, || build_whole_parents(machine));
                            let mut marked = false;
                            for (_, arg_indices) in async_args {
                                for idx in arg_indices {
                                    if let Some(arg) =
                                        call.structural_arguments.get(idx).and_then(whole_borrow)
                                    {
                                        mark_with_whole_parents(arg, parents, &mut shared_places);
                                        marked = true;
                                    }
                                }
                            }
                            if marked {
                                propagate_block_shared(block, &mut shared_places);
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        let terminator_site = block.operations.last().map(|op| op.id).unwrap_or_else(|| {
            semantic_vocabulary::OperationId::new(1).expect("non-zero operation id")
        });
        if let Some((_, call)) = block.terminator.declared_invocation() {
            match SelectedCall::resolve(call.callee, boundary) {
                Some(resolved) if resolved.owes_import_progress() => {
                    return Some(PrivateWaitFailure {
                        machine: machine.id,
                        operation: terminator_site,
                        cause: ProgressFailure::UnprovedImport,
                    });
                }
                Some(SelectedCall::Local(id)) => {
                    if let Some(failure) = visit(
                        id,
                        terminator_site,
                        call.structural_arguments,
                        &shared_places,
                    ) {
                        return Some(failure);
                    }
                }
                _ => {}
            }
        }
        for (_, actions) in block.terminator.cleanup_rosters() {
            for action in actions {
                if let TerminalAffineCleanupAction::InvokeOwned(invocation) = action {
                    let site = block.operations.last().map(|op| op.id).unwrap_or_else(|| {
                        semantic_vocabulary::OperationId::new(1).expect("non-zero operation id")
                    });
                    if let Some(failure) = visit(
                        invocation.cleanup_machine,
                        site,
                        std::slice::from_ref(&invocation.subject),
                        &shared_places,
                    ) {
                        return Some(failure);
                    }
                }
            }
        }
        let mut queue_edge = |target, structural_arguments: &[StructuralArgument]| {
            if shared_places.entries().next().is_none() {
                pending.push((machine_id, target, 0, Facts::default()));
                return;
            }
            let target_shared = machine
                .block(&target)
                .map_or_else(SharedPlaces::default, |dest| {
                    edge_shared(dest, structural_arguments, &shared_places)
                });
            pending.push((machine_id, target, 0, target_shared));
        };
        match &block.terminator {
            Terminator::Jump {
                target,
                structural_arguments,
                ..
            } => queue_edge(*target, structural_arguments),
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                queue_edge(when_true.target, &when_true.structural_arguments);
                queue_edge(when_false.target, &when_false.structural_arguments);
            }
            Terminator::StructuralCase { cases, .. } => {
                for edge in cases {
                    queue_edge(edge.target, &edge.structural_arguments);
                }
            }
            _ => {
                for target in block.terminator.successor_target_iter() {
                    queue_edge(target, &[]);
                }
            }
        }
    }
    None
}

fn edge_shared(
    dest: &terminal_psi::Block,
    args: &[StructuralArgument],
    shared: &SharedPlaces,
) -> SharedPlaces {
    let mut next = shared.clone();
    for place in super::activation::rebound_places(dest) {
        next.remove(&place);
    }
    // Parallel assignment reads the old bindings, including on a self edge.
    for (formal, arg) in dest.structural_parameters.iter().zip(args) {
        if shared_borrow(arg, shared) {
            next.insert(formal.place, ());
        }
    }
    next
}

fn whole_borrow(arg: &StructuralArgument) -> Option<PlaceId> {
    (arg.path.is_empty() && arg.access != terminal_psi::StructuralAccess::Owned)
        .then_some(arg.place)
}

fn direct_sub_borrow(arg: &StructuralArgument) -> Option<PlaceId> {
    (arg.access != terminal_psi::StructuralAccess::Owned
        && !arg
            .path
            .iter()
            .any(|seg| matches!(seg, terminal_psi::StructuralPathSegment::Referent)))
    .then_some(arg.place)
}

fn shared_borrow(arg: &StructuralArgument, shared: &SharedPlaces) -> bool {
    direct_sub_borrow(arg).is_some_and(|place| shared.get(&place).is_some())
}

// A structural operation can consume shared inputs and still produce
// fresh private storage. Propagate only explicit whole aliases upward,
// while downward sharing covers direct non-referent sub-projections.
fn alias_source(op: &terminal_psi::OperationKind) -> Option<PlaceId> {
    match op {
        terminal_psi::OperationKind::EstablishReference {
            source,
            storage: None,
        }
        | terminal_psi::OperationKind::EstablishAccessReference {
            source,
            resident: None,
        }
        | terminal_psi::OperationKind::UpgradeMutability { source } => whole_borrow(source),
        _ => None,
    }
}

fn sub_alias_source(op: &terminal_psi::OperationKind) -> Option<PlaceId> {
    match op {
        terminal_psi::OperationKind::EstablishReference {
            source,
            storage: None,
        }
        | terminal_psi::OperationKind::EstablishAccessReference {
            source,
            resident: None,
        }
        | terminal_psi::OperationKind::UpgradeMutability { source } => direct_sub_borrow(source),
        _ => None,
    }
}

fn propagate_block_shared(block: &terminal_psi::Block, shared_places: &mut SharedPlaces) {
    if shared_places.entries().next().is_none() {
        return;
    }
    for op in &block.operations {
        if let Some(res) = op.result.as_structural()
            && let Some(parent) = sub_alias_source(&op.kind)
            && shared_places.get(&parent).is_some()
        {
            shared_places.insert(res.place, ());
        }
    }
}

// At a join the worker receives only the selected argument. Retain a
// parent only when every incoming edge names the same whole borrow.
type WholeParents = Facts<PlaceId, Option<PlaceId>>;

fn record_parent(parents: &mut WholeParents, child: PlaceId, incoming: Option<PlaceId>) {
    let parent = parents.get_or_insert_with(child, || incoming);
    if *parent != incoming {
        *parent = None;
    }
}

fn build_whole_parents(machine: &terminal_psi::TerminalMachine) -> WholeParents {
    let mut parents = WholeParents::default();
    for block in &machine.blocks {
        for op in &block.operations {
            if let Some(res) = op.result.as_structural() {
                record_parent(&mut parents, res.place, alias_source(&op.kind));
            }
        }
        let mut add_edge = |target: &BlockId, args: &[StructuralArgument]| {
            if let Some(dest) = machine.block(target) {
                for (index, formal) in dest.structural_parameters.iter().enumerate() {
                    record_parent(
                        &mut parents,
                        formal.place,
                        args.get(index).and_then(whole_borrow),
                    );
                }
            }
        };
        match &block.terminator {
            Terminator::Jump {
                target,
                structural_arguments,
                ..
            } => add_edge(target, structural_arguments),
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                add_edge(&when_true.target, &when_true.structural_arguments);
                add_edge(&when_false.target, &when_false.structural_arguments);
            }
            Terminator::StructuralCase { cases, .. } => {
                for edge in cases {
                    add_edge(&edge.target, &edge.structural_arguments);
                }
            }
            _ => {}
        }
    }
    parents
}

fn mark_with_whole_parents(
    mut place: PlaceId,
    parents: &WholeParents,
    shared_places: &mut SharedPlaces,
) {
    while shared_places.insert(place, ()).is_none() {
        let Some(&Some(parent)) = parents.get(&place) else {
            break;
        };
        place = parent;
    }
}

#[test]
fn later_resume_does_not_weaken_an_earlier_scan() {
    let machine = MachineId::new(1).unwrap();
    let block = BlockId::new(1).unwrap();
    let place = PlaceId::new(1).unwrap();
    let mut visited = Facts::default();
    let early = (machine, block, 0);
    let late = (machine, block, 5);
    let mut shared = SharedPlaces::default();
    shared.insert(place, ());
    assert!(needs_scan(&mut visited, early, &mut shared));
    assert!(needs_scan(&mut visited, late, &mut SharedPlaces::default()));
    // A private wait in operations 0..5 still needs checking.
    assert!(needs_scan(
        &mut visited,
        early,
        &mut SharedPlaces::default()
    ));
    assert!(!needs_scan(&mut visited, early, &mut shared));
    assert!(!needs_scan(
        &mut visited,
        late,
        &mut SharedPlaces::default()
    ));
}

#[test]
fn sharing_a_choice_does_not_share_every_incoming_place() {
    let left = PlaceId::new(1).unwrap();
    let right = PlaceId::new(2).unwrap();
    let joined = PlaceId::new(3).unwrap();
    let reference = PlaceId::new(4).unwrap();
    let mut parents = Facts::default();
    record_parent(&mut parents, joined, Some(left));
    record_parent(&mut parents, joined, Some(right));
    record_parent(&mut parents, joined, Some(left));
    record_parent(&mut parents, reference, Some(joined));
    let mut shared = SharedPlaces::default();
    mark_with_whole_parents(reference, &parents, &mut shared);
    assert!(shared.get(&reference).is_some());
    assert!(shared.get(&joined).is_some());
    assert!(shared.get(&left).is_none());
    assert!(shared.get(&right).is_none());
}

#[test]
fn only_identical_whole_borrows_survive_a_join() {
    use terminal_psi::{StructuralAccess, StructuralPathSegment, TerminalIdentityIndex};
    let source = PlaceId::new(1).unwrap();
    let joined = PlaceId::new(2).unwrap();
    let whole = StructuralArgument::whole(source, StructuralAccess::SharedBorrow);
    let mut field = whole.clone();
    field
        .path
        .push(StructuralPathSegment::Field(TerminalIdentityIndex(1)));
    let copy = StructuralArgument::whole(source, StructuralAccess::Owned);
    for (incoming, expected) in [(&whole, true), (&field, false), (&copy, false)] {
        let mut parents = WholeParents::default();
        record_parent(&mut parents, joined, whole_borrow(&whole));
        record_parent(&mut parents, joined, whole_borrow(incoming));
        let mut shared = SharedPlaces::default();
        mark_with_whole_parents(joined, &parents, &mut shared);
        assert_eq!(shared.get(&source).is_some(), expected);
    }
}

#[test]
fn reentry_forgets_prior_allocations_but_transfers_actual_arguments() {
    use semantic_vocabulary::{EdgeId, OperationId, StructuralTypeId};
    use terminal_psi::{
        Block, Operation, OperationKind, OperationResult, StructuralAccess, StructuralMultiplicity,
    };
    let outer = PlaceId::new(1).unwrap();
    let param = PlaceId::new(2).unwrap();
    let fresh = PlaceId::new(3).unwrap();
    let ty = StructuralTypeId::new(1).unwrap();
    let mut block = Block::plain(
        BlockId::new(1).unwrap(),
        vec![],
        Terminator::ReturnUnit {
            edge: EdgeId::new(1).unwrap(),
            cleanup_actions: vec![],
        },
    );
    block
        .structural_parameters
        .push(terminal_psi::StructuralParameterDeclaration {
            place: param,
            position: 0,
            structural_type: ty,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::SharedBorrow,
            qualifications: vec![],
            projected_qualifications: vec![],
            additional_input_qualifications: vec![],
        });
    block.operations.push(Operation::unsuspended(
        OperationId::new(1).unwrap(),
        OperationResult::Structural(Box::new(terminal_psi::StructuralOperationResult {
            place: fresh,
            structural_type: ty,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: vec![],
            projected_qualifications: vec![],
            additional_input_qualifications: vec![],
            qualification_establishments: vec![],
            claims: vec![],
        })),
        OperationKind::EstablishZeroedStructural {},
    ));
    let mut shared = SharedPlaces::default();
    shared.insert(outer, ());
    shared.insert(fresh, ());
    let arg = StructuralArgument::whole(fresh, StructuralAccess::SharedBorrow);
    let next = edge_shared(&block, std::slice::from_ref(&arg), &shared);
    assert!(next.get(&outer).is_some());
    assert!(next.get(&param).is_some());
    assert!(next.get(&fresh).is_none());
    let later = edge_shared(&block, &[arg], &next);
    assert!(later.get(&outer).is_some());
    assert!(later.get(&param).is_none());
}
