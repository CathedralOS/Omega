// Identify asynchronous native callback boundaries (such as OS thread
// spawners) whose spawned entry machines atomically mutate shared state passed
// from the caller.

use super::facts::Facts;
use super::selected::{BoundaryResolver, SelectedCall};
use semantic_vocabulary::{BlockId, BoundaryMachineId, MachineId, OperationId, PlaceId};
use terminal_psi::{
    AtomicAccessEvent, OperationKind, StructuralAccess, StructuralArgument, TargetMachineCallable,
    TerminalMachine, TerminalModule, Terminator,
};

/// A field-level atomic mutation performed by a spawned asynchronous callback on
/// a uniquely matched borrowed argument of the spawning boundary call.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct AsyncMutation {
    pub arg_index: usize, // Index into the spawning boundary call's `structural_arguments`.
    pub callback_param: usize, // Index into the callback machine's `structural_parameters`.
    pub path: Vec<terminal_psi::StructuralPathSegment>, // Normalized field/fixed-index path (referents stripped).
    /// `None` when the write is reachable from the callback entry without first
    /// traversing a non-`Terminates` control cycle or blocking call. Otherwise
    /// `Some(wait_paths)` lists the normalized field paths on `callback_param`
    /// atomically observed inside the callback's blocking cycles/callees.
    pub blocked_on:
        Option<crate::borrowed_storage::SegmentPool<terminal_psi::StructuralPathSegment>>,
}

/// Returns the `(callback_machine, mutations)` pairs spawned by calling
/// `boundary_slot` at `(caller_machine, caller_operation)` when the boundary has
/// an asynchronous native callback binder (`!invokes_synchronously`) whose entry
/// body atomically writes or RMWs uniquely type-matched borrowed argument(s).
pub(super) fn async_mutating_callback_fields(
    module: &TerminalModule,
    caller_machine: MachineId,
    caller_operation: OperationId,
    boundary_slot: BoundaryMachineId,
    structural_arguments: &[StructuralArgument],
    boundary: BoundaryResolver<'_>,
) -> Vec<(MachineId, Vec<AsyncMutation>)> {
    if structural_arguments.is_empty() {
        return Vec::new();
    }
    let Some(caller) = module.machine(caller_machine) else {
        return Vec::new();
    };
    let binders = async_binders_for_boundary(module, boundary_slot);
    if binders.is_empty() {
        return Vec::new();
    }

    let mut result = Vec::new();
    for app in &module.interfaces.callback_applications {
        if app.registrar_machine != caller_machine || app.registrar != caller_operation {
            continue;
        }
        if !binders.contains(&app.static_machine_ordinal) {
            continue;
        }
        let Some(cb_id) = find_callback_machine(module, &app.body) else {
            continue;
        };
        let Some(cb_machine) = module.machine(cb_id) else {
            continue;
        };
        let (mutated_fields, blocked_wait_fields) =
            mutated_atomic_fields(module, cb_machine, boundary);
        if mutated_fields.is_empty() {
            continue;
        }
        let unwrap_reference = |ty| match module.structural_type(ty).map(|row| &row.shape) {
            Some(terminal_psi::StructuralTypeShape::Reference { referent, .. }) => *referent,
            _ => ty,
        };
        let mut mutations = Vec::new();
        for &(param_idx, ref path, reach) in &mutated_fields {
            let Some(formal) = cb_machine.structural_parameters.get(param_idx) else {
                continue;
            };
            let formal_ty = unwrap_reference(formal.structural_type);
            // Fail closed when zero or multiple borrowed actuals share `formal_ty`,
            // avoiding cross-producting mutated fields across distinct arguments.
            let mut unique_actual: Option<usize> = None;
            let mut ambiguous = false;
            for (arg_idx, actual) in structural_arguments.iter().enumerate() {
                if actual.access == StructuralAccess::Owned {
                    continue;
                }
                let Some(actual_ty) = structural_argument_type(module, caller, actual) else {
                    continue;
                };
                if unwrap_reference(actual_ty) == formal_ty {
                    if unique_actual.is_some() {
                        ambiguous = true;
                        break;
                    }
                    unique_actual = Some(arg_idx);
                }
            }
            let (Some(arg_index), false) = (unique_actual, ambiguous) else {
                continue;
            };
            let blocked_on = match reach {
                ReachState::EntryMust => None,
                ReachState::WaitGated => {
                    // Fail closed if the callback blocks on a different parameter
                    // whose writes we cannot match against `arg_index`.
                    if blocked_wait_fields.iter().any(|(p, _)| *p != param_idx) {
                        continue;
                    }
                    let mut wait_refs: Vec<&[terminal_psi::StructuralPathSegment]> =
                        blocked_wait_fields
                            .iter()
                            .filter(|(p, _)| *p == param_idx)
                            .map(|(_, wp)| wp.as_slice())
                            .collect();
                    if wait_refs.len() > 1 && wait_refs.windows(2).any(|pair| pair[0] >= pair[1]) {
                        wait_refs.sort_unstable();
                        wait_refs.dedup();
                    }
                    let mut wait_pool = crate::borrowed_storage::SegmentPool::default();
                    for wait_path in wait_refs {
                        let _ = wait_pool.push(wait_path);
                    }
                    Some(wait_pool)
                }
                // Conditional writes outside an unconditionally entered wait loop
                // carry an empty wait list so they fail closed unless
                // `LockOrderSummary::guaranteed_writes` proves every return path
                // writes the field.
                ReachState::Conditional => Some(crate::borrowed_storage::SegmentPool::default()),
            };
            if let Some(existing) = mutations.iter_mut().find(|m: &&mut AsyncMutation| {
                m.arg_index == arg_index && m.callback_param == param_idx && m.path == *path
            }) {
                match (&mut existing.blocked_on, &blocked_on) {
                    (_, None) => existing.blocked_on = None,
                    (None, _) => {}
                    (Some(existing_waits), Some(new_waits)) => {
                        for wait_path in new_waits.iter() {
                            if !existing_waits
                                .iter()
                                .any(|existing_path| existing_path == wait_path)
                            {
                                let _ = existing_waits.push(wait_path);
                            }
                        }
                    }
                }
            } else {
                mutations.push(AsyncMutation {
                    arg_index,
                    callback_param: param_idx,
                    path: path.clone(),
                    blocked_on,
                });
            }
        }
        if !mutations.is_empty() {
            result.push((cb_id, mutations));
        }
    }
    result
}

/// Returns the `(callback_machine, argument_indices)` pairs spawned by calling
/// `boundary_slot` at `(caller_machine, caller_operation)` when the boundary has
/// an asynchronous native callback binder (`!invokes_synchronously`) whose entry
/// body atomically writes or RMWs uniquely type-matched shared argument(s).
pub(super) fn async_mutating_callback_args(
    module: &TerminalModule,
    caller_machine: MachineId,
    caller_operation: OperationId,
    boundary_slot: BoundaryMachineId,
    structural_arguments: &[StructuralArgument],
    boundary: BoundaryResolver<'_>,
) -> Vec<(MachineId, Vec<usize>)> {
    async_mutating_callback_fields(
        module,
        caller_machine,
        caller_operation,
        boundary_slot,
        structural_arguments,
        boundary,
    )
    .into_iter()
    .map(|(cb_id, mutations)| {
        let mut arg_indices: Vec<usize> = mutations.into_iter().map(|m| m.arg_index).collect();
        if arg_indices.len() > 1 && arg_indices.windows(2).any(|pair| pair[0] >= pair[1]) {
            arg_indices.sort_unstable();
            arg_indices.dedup();
        }
        (cb_id, arg_indices)
    })
    .collect()
}

fn async_binders_for_boundary(
    module: &TerminalModule,
    boundary_slot: BoundaryMachineId,
) -> Vec<u32> {
    let mut ordinals = Vec::new();
    for sig_decl in &module.interfaces.calling_signatures {
        if sig_decl.boundary != boundary_slot {
            continue;
        }
        let Ok(sig_id) = sig_decl.application else {
            continue;
        };
        let Some(abi_decl) = module.calling_abi_signature(sig_id) else {
            continue;
        };
        let Ok(storage) = &abi_decl.storage else {
            continue;
        };
        for binder in &storage.telescope.binders {
            if !binder.invokes_synchronously && !ordinals.contains(&binder.static_machine_ordinal) {
                ordinals.push(binder.static_machine_ordinal);
            }
        }
    }
    ordinals
}

fn find_callback_machine(
    module: &TerminalModule,
    target: &terminal_psi::CheckedMachineDeclaration,
) -> Option<MachineId> {
    module.machines.iter().find_map(|m| {
        let decl = m.declaration.as_ref()?;
        decl.same_identity_as(&module.identities, target, &module.identities)
            .then_some(m.id)
    })
}

fn structural_argument_type(
    module: &TerminalModule,
    machine: &TerminalMachine,
    arg: &StructuralArgument,
) -> Option<semantic_vocabulary::StructuralTypeId> {
    let mut ty = machine.structural_place_type(arg.place)?;
    for segment in &arg.path {
        let row = module.structural_type(ty)?;
        ty = match segment {
            terminal_psi::StructuralPathSegment::Referent => match row.shape {
                terminal_psi::StructuralTypeShape::Reference { referent, .. } => referent,
                _ => return None,
            },
            terminal_psi::StructuralPathSegment::Field(identity) => row
                .shape
                .fields()
                .find(|f| f.identity == *identity)?
                .field_type
                .as_structural()?,
            terminal_psi::StructuralPathSegment::FixedRange { .. }
            | terminal_psi::StructuralPathSegment::RuntimeIndex { .. }
            | terminal_psi::StructuralPathSegment::FixedIndex(_)
            | terminal_psi::StructuralPathSegment::AllElements => match row.shape {
                terminal_psi::StructuralTypeShape::FixedArray { element, .. }
                | terminal_psi::StructuralTypeShape::ElementView { element, .. } => element,
                _ => return None,
            },
            terminal_psi::StructuralPathSegment::RepresentationView {
                structural_type, ..
            } => *structural_type,
            terminal_psi::StructuralPathSegment::Case(_) => return None,
        };
    }
    Some(ty)
}

type ParamPath = (usize, Vec<terminal_psi::StructuralPathSegment>);

fn normalize_path(
    segments: &[terminal_psi::StructuralPathSegment],
) -> Option<Vec<terminal_psi::StructuralPathSegment>> {
    let mut out = Vec::with_capacity(segments.len());
    for seg in segments {
        match seg {
            terminal_psi::StructuralPathSegment::Field(id) => {
                out.push(terminal_psi::StructuralPathSegment::Field(*id));
            }
            terminal_psi::StructuralPathSegment::FixedIndex(idx) => {
                out.push(terminal_psi::StructuralPathSegment::FixedIndex(*idx));
            }
            terminal_psi::StructuralPathSegment::Referent => {}
            terminal_psi::StructuralPathSegment::RuntimeIndex { .. }
            | terminal_psi::StructuralPathSegment::FixedRange { .. }
            | terminal_psi::StructuralPathSegment::AllElements
            | terminal_psi::StructuralPathSegment::RepresentationView { .. }
            | terminal_psi::StructuralPathSegment::Case(_) => return None,
        }
    }
    Some(out)
}

fn append_normalized(
    prefix: &[terminal_psi::StructuralPathSegment],
    normalized_suffix: &[terminal_psi::StructuralPathSegment],
) -> Vec<terminal_psi::StructuralPathSegment> {
    let mut out = Vec::with_capacity(prefix.len() + normalized_suffix.len());
    out.extend_from_slice(prefix);
    out.extend_from_slice(normalized_suffix);
    out
}

fn append_path(
    prefix: &[terminal_psi::StructuralPathSegment],
    suffix: &[terminal_psi::StructuralPathSegment],
) -> Option<Vec<terminal_psi::StructuralPathSegment>> {
    let mut out = Vec::with_capacity(prefix.len() + suffix.len());
    out.extend_from_slice(prefix);
    for seg in suffix {
        match seg {
            terminal_psi::StructuralPathSegment::Field(id) => {
                out.push(terminal_psi::StructuralPathSegment::Field(*id));
            }
            terminal_psi::StructuralPathSegment::FixedIndex(idx) => {
                out.push(terminal_psi::StructuralPathSegment::FixedIndex(*idx));
            }
            terminal_psi::StructuralPathSegment::Referent => {}
            terminal_psi::StructuralPathSegment::RuntimeIndex { .. }
            | terminal_psi::StructuralPathSegment::FixedRange { .. }
            | terminal_psi::StructuralPathSegment::AllElements
            | terminal_psi::StructuralPathSegment::RepresentationView { .. }
            | terminal_psi::StructuralPathSegment::Case(_) => return None,
        }
    }
    Some(out)
}

fn is_in_call_cycle(
    module: &TerminalModule,
    target: MachineId,
    boundary: BoundaryResolver<'_>,
) -> bool {
    let mut visited = Facts::<MachineId, ()>::default();
    let mut stack = vec![target];
    while let Some(current) = stack.pop() {
        let Some(machine) = module.machine(current) else {
            continue;
        };
        let mut visit_call = |callee: TargetMachineCallable| {
            if let Some(SelectedCall::Local(callee_id)) = SelectedCall::resolve(callee, boundary) {
                if callee_id == target {
                    return true;
                }
                if visited.insert(callee_id, ()).is_none() {
                    stack.push(callee_id);
                }
            }
            false
        };
        for block in &machine.blocks {
            for op in &block.operations {
                if let Some(call) = op.declared_invocation()
                    && visit_call(call.callee)
                {
                    return true;
                }
            }
            if let Some((_, call)) = block.terminator.declared_invocation()
                && visit_call(call.callee)
            {
                return true;
            }
        }
    }
    false
}

fn op_may_block(
    module: &TerminalModule,
    op: &terminal_psi::Operation,
    boundary: BoundaryResolver<'_>,
) -> bool {
    if op.kind.callable_invocation().is_some() {
        return true;
    }
    if let Some(call) = op.declared_invocation() {
        return match SelectedCall::resolve(call.callee, boundary) {
            Some(SelectedCall::Local(callee_id)) => module.machine(callee_id).is_none_or(|m| {
                m.contract.termination != semantic_vocabulary::Termination::Terminates
            }),
            _ => match call.callee {
                TargetMachineCallable::Boundary(slot) => module
                    .boundary_machine(slot)
                    .is_none_or(|row| !row.unconditional_termination),
                TargetMachineCallable::Machine(_) => true,
            },
        };
    }
    false
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum ReachState {
    /// Reached only past a conditional branch or trapping op before entering any
    /// blocking region. Never backs a wait on its own; only
    /// `LockOrderSummary::guaranteed_writes` can prove all return paths write it.
    Conditional,
    /// Reached inside a blocking cycle or post-blocking region entered
    /// unconditionally from the callback entry prefix (such as a worker pool's
    /// dispatch loop). Admitted only when the caller guarantees writes to every
    /// observed wait field.
    WaitGated,
    /// Unconditionally executed on the straight-line, non-blocking, non-trapping
    /// entry prefix before any branch or cycle.
    EntryMust,
}

/// Dense per-block reachability table indexed directly by block ordinal
/// (`0..machine.blocks.len()`), replacing three `Facts<BlockId, ...>` tables
/// with `O(B + E)` construction and `O(1)` per-block lookups.
struct BlockReachTable {
    contiguous_base: Option<u64>, // `Some(base)` when block IDs are `base..base+len`; `index` is empty then.
    index: Vec<(BlockId, u32)>,   // Sorted `(BlockId, block_idx)` fallback for sparse block IDs.
    states: Vec<Option<ReachState>>, // Parallel to `machine.blocks`; `None` means unreachable.
}

impl BlockReachTable {
    fn from_machine(machine: &TerminalMachine) -> Self {
        Self::from_block_ids(machine.blocks.iter().map(|block| block.id))
    }

    fn from_block_ids<I>(ids: I) -> Self
    where
        I: ExactSizeIterator<Item = BlockId> + Clone,
    {
        let count = ids.len();
        let mut iter = ids.clone();
        let contiguous_base = iter.next().and_then(|first| {
            let base = first.get();
            iter.enumerate()
                .all(|(offset, id)| base.checked_add(offset as u64 + 1) == Some(id.get()))
                .then_some(base)
        });
        let index = if contiguous_base.is_some() || count == 0 {
            Vec::new()
        } else {
            let mut rows: Vec<(BlockId, u32)> =
                ids.enumerate().map(|(idx, id)| (id, idx as u32)).collect();
            rows.sort_unstable_by_key(|&(id, _)| id);
            rows
        };
        Self {
            contiguous_base,
            index,
            states: vec![None; count],
        }
    }

    #[inline]
    fn lookup(&self, id: BlockId) -> Option<usize> {
        if let Some(base) = self.contiguous_base {
            let offset = id.get().checked_sub(base)?;
            let idx = usize::try_from(offset).ok()?;
            (idx < self.states.len()).then_some(idx)
        } else {
            self.index
                .binary_search_by_key(&id, |&(bid, _)| bid)
                .ok()
                .map(|pos| self.index[pos].1 as usize)
        }
    }

    #[inline]
    fn state(&self, block_idx: usize) -> Option<ReachState> {
        self.states[block_idx]
    }
}

fn block_reach_states(
    module: &TerminalModule,
    machine: &TerminalMachine,
    boundary: BoundaryResolver<'_>,
    caller_state: ReachState,
) -> BlockReachTable {
    let mut table = BlockReachTable::from_machine(machine);
    let Some(entry_idx) = table.lookup(machine.entry) else {
        return table;
    };
    let mut stack = vec![entry_idx];
    if caller_state != ReachState::EntryMust {
        table.states[entry_idx] = Some(caller_state);
        while let Some(idx) = stack.pop() {
            for (_, target) in machine.blocks[idx].terminator.successor_edge_iter() {
                if let Some(target_idx) = table.lookup(target)
                    && table.states[target_idx].is_none()
                {
                    table.states[target_idx] = Some(caller_state);
                    stack.push(target_idx);
                }
            }
        }
        return table;
    }

    let block_count = machine.blocks.len();
    let mut reachable = vec![false; block_count];
    reachable[entry_idx] = true;
    while let Some(idx) = stack.pop() {
        for (_, target) in machine.blocks[idx].terminator.successor_edge_iter() {
            if let Some(target_idx) = table.lookup(target)
                && !reachable[target_idx]
            {
                reachable[target_idx] = true;
                stack.push(target_idx);
            }
        }
    }

    let mut in_cycle = vec![false; block_count];
    if let Ok(cycles) = crate::control_graph::control_cycle_members(machine) {
        for scc in cycles {
            for id in scc {
                if let Some(idx) = table.lookup(id) {
                    in_cycle[idx] = true;
                }
            }
        }
    }

    // Strict Must entry prefix: only blocks unconditionally executed on EVERY
    // path from `machine.entry` before any multi-arm branch, control cycle,
    // blocking call, or trapping operation. When the prefix enters a control
    // cycle or passes a blocking call (without a preceding trap or branch),
    // blocks reachable from that point enter `WaitGated`. Blocks reached only
    // past a pre-wait multi-arm branch or trap remain `Conditional`.
    let mut wait_gated_seeds = stack;
    let mut current = Some(entry_idx);
    while let Some(idx) = current {
        if in_cycle[idx] {
            wait_gated_seeds.push(idx);
            break;
        }
        if table.states[idx].is_some() {
            break;
        }
        table.states[idx] = Some(ReachState::EntryMust);
        let block = &machine.blocks[idx];
        let mut exit_state = ReachState::EntryMust;
        for op in &block.operations {
            if matches!(op.kind, OperationKind::TrappingInteger { .. }) {
                if exit_state == ReachState::EntryMust {
                    exit_state = ReachState::Conditional;
                }
                break;
            }
            if op_may_block(module, op, boundary) {
                exit_state = ReachState::WaitGated;
                break;
            }
        }
        match exit_state {
            ReachState::EntryMust => {
                current = match &block.terminator {
                    Terminator::Jump { target, .. } => table.lookup(*target).and_then(|t_idx| {
                        if in_cycle[t_idx] {
                            wait_gated_seeds.push(t_idx);
                            None
                        } else {
                            Some(t_idx)
                        }
                    }),
                    _ => None,
                };
            }
            ReachState::WaitGated => {
                for (_, target) in block.terminator.successor_edge_iter() {
                    if let Some(t_idx) = table.lookup(target)
                        && table.states[t_idx].is_none()
                    {
                        wait_gated_seeds.push(t_idx);
                    }
                }
                break;
            }
            ReachState::Conditional => break,
        }
    }

    while let Some(idx) = wait_gated_seeds.pop() {
        if table.states[idx].is_some() {
            continue;
        }
        table.states[idx] = Some(ReachState::WaitGated);
        for (_, target) in machine.blocks[idx].terminator.successor_edge_iter() {
            if let Some(t_idx) = table.lookup(target)
                && table.states[t_idx].is_none()
            {
                wait_gated_seeds.push(t_idx);
            }
        }
    }

    for (idx, &is_reach) in reachable.iter().enumerate() {
        if is_reach && table.states[idx].is_none() {
            table.states[idx] = Some(ReachState::Conditional);
        }
    }
    table
}

/// Returns `(mutated_fields, blocked_wait_fields)`:
/// - `mutated_fields`: `(param_idx, field_path, reach)` triples for entry
///   structural parameters of `entry` on which `entry` (or a reachable `Local`
///   callee) performs a reachable non-load atomic write/RMW.
/// - `blocked_wait_fields`: `(param_idx, field_path)` pairs atomically observed
///   inside unconditionally entered blocking cycles or post-blocking regions of
///   `entry`.
fn mutated_atomic_fields(
    module: &TerminalModule,
    entry: &TerminalMachine,
    boundary: BoundaryResolver<'_>,
) -> (
    Vec<(usize, Vec<terminal_psi::StructuralPathSegment>, ReachState)>,
    Vec<ParamPath>,
) {
    let mut visited = Facts::<(MachineId, ReachState), Vec<(usize, Vec<ParamPath>)>>::default();
    let initial_map: Vec<(usize, Vec<ParamPath>)> = (0..entry.structural_parameters.len())
        .map(|i| (i, vec![(i, Vec::new())]))
        .collect();
    let mut worklist: Vec<(MachineId, ReachState, Vec<(usize, Vec<ParamPath>)>)> =
        vec![(entry.id, ReachState::EntryMust, initial_map)];
    let mut mutated: Vec<(usize, Vec<terminal_psi::StructuralPathSegment>, ReachState)> =
        Vec::new();
    let mut blocked_wait_fields: Vec<ParamPath> = Vec::new();
    while let Some((machine_id, caller_state, param_map)) = worklist.pop() {
        if param_map.is_empty() {
            continue;
        }
        let seen = visited.get_or_insert_with((machine_id, caller_state), Vec::new);
        let mut new_origins = false;
        for (callee_p, roots) in &param_map {
            if let Some((_, existing)) = seen.iter_mut().find(|(p, _)| p == callee_p) {
                for r in roots {
                    if !existing.contains(r) {
                        existing.push(r.clone());
                        new_origins = true;
                    }
                }
            } else {
                seen.push((*callee_p, roots.clone()));
                new_origins = true;
            }
        }
        if !new_origins {
            continue;
        }
        let active_map = seen.clone();
        let Some(machine) = module.machine(machine_id) else {
            continue;
        };
        let block_reach = block_reach_states(module, machine, boundary, caller_state);
        let mut place_origin: Facts<PlaceId, Vec<ParamPath>> = Facts::default();
        for (callee_p, roots) in &active_map {
            if let Some(formal) = machine.structural_parameters.get(*callee_p) {
                place_origin.insert(formal.place, roots.clone());
            }
        }
        let mut projected_buf: Vec<ParamPath> = Vec::new();
        let mut changed = true;
        while changed {
            changed = false;
            for (block_idx, block) in machine.blocks.iter().enumerate() {
                if block_reach.state(block_idx).is_none() {
                    continue;
                }
                for op in &block.operations {
                    if let Some(res) = op.result.as_structural() {
                        match &op.kind {
                            OperationKind::EstablishReference { source, .. }
                            | OperationKind::EstablishAccessReference { source, .. } => {
                                if let Some(suffix) = normalize_path(&source.path)
                                    && let Some(origins) = place_origin.get(&source.place)
                                {
                                    project_origins_into(origins, &suffix, &mut projected_buf);
                                    record_origins(
                                        &mut place_origin,
                                        res.place,
                                        &projected_buf,
                                        &mut changed,
                                    );
                                }
                            }
                            OperationKind::StructuralLeafCopy { source, path } => {
                                if let Some(suffix) = normalize_path(path)
                                    && let Some(origins) = place_origin.get(source)
                                {
                                    project_origins_into(origins, &suffix, &mut projected_buf);
                                    record_origins(
                                        &mut place_origin,
                                        res.place,
                                        &projected_buf,
                                        &mut changed,
                                    );
                                }
                            }
                            _ => {}
                        }
                    }
                }
                match &block.terminator {
                    Terminator::Jump {
                        target,
                        structural_arguments,
                        ..
                    } => propagate_edge_origins(
                        machine,
                        &block_reach,
                        &mut place_origin,
                        &mut projected_buf,
                        target,
                        structural_arguments,
                        &mut changed,
                    ),
                    Terminator::Conditional {
                        when_true,
                        when_false,
                        ..
                    } => {
                        propagate_edge_origins(
                            machine,
                            &block_reach,
                            &mut place_origin,
                            &mut projected_buf,
                            &when_true.target,
                            &when_true.structural_arguments,
                            &mut changed,
                        );
                        propagate_edge_origins(
                            machine,
                            &block_reach,
                            &mut place_origin,
                            &mut projected_buf,
                            &when_false.target,
                            &when_false.structural_arguments,
                            &mut changed,
                        );
                    }
                    Terminator::StructuralCase { cases, .. } => {
                        for edge in cases {
                            propagate_edge_origins(
                                machine,
                                &block_reach,
                                &mut place_origin,
                                &mut projected_buf,
                                &edge.target,
                                &edge.structural_arguments,
                                &mut changed,
                            );
                        }
                    }
                    _ => {}
                }
            }
        }
        let mut queue_call = |callee: TargetMachineCallable,
                              args: &[StructuralArgument],
                              call_state: ReachState| {
            if let Some(SelectedCall::Local(callee_id)) = SelectedCall::resolve(callee, boundary)
                && let Some(callee) = module.machine(callee_id)
            {
                let mut callee_params = Vec::new();
                for (idx, actual) in args.iter().enumerate() {
                    if actual.access != StructuralAccess::Owned
                        && let Some(origins) = place_origin.get(&actual.place)
                        && idx < callee.structural_parameters.len()
                    {
                        let projected: Vec<ParamPath> = origins
                            .iter()
                            .filter_map(|(p, pref)| Some((*p, append_path(pref, &actual.path)?)))
                            .collect();
                        if !projected.is_empty() {
                            callee_params.push((idx, projected));
                        }
                    }
                }
                if !callee_params.is_empty() {
                    // A non-`Terminates` callee outside any call-graph cycle
                    // keeps its `EntryMust` entry prefix while its internal
                    // cycles and post-blocking blocks transition to `WaitGated`.
                    // A callee inside a call-graph cycle enters `WaitGated`
                    // directly when reached from `EntryMust`.
                    let callee_state = match call_state {
                        ReachState::EntryMust => {
                            if callee.contract.termination
                                == semantic_vocabulary::Termination::Terminates
                                || !is_in_call_cycle(module, callee_id, boundary)
                            {
                                ReachState::EntryMust
                            } else {
                                ReachState::WaitGated
                            }
                        }
                        other => other,
                    };
                    worklist.push((callee_id, callee_state, callee_params));
                }
            }
        };
        let mut block_scalars: Facts<semantic_vocabulary::ValueId, super::Scalar> =
            Facts::default();
        for (block_idx, block) in machine.blocks.iter().enumerate() {
            let Some(mut op_state) = block_reach.state(block_idx) else {
                continue;
            };
            block_scalars.clear();
            for op in &block.operations {
                if let Some(value) = super::spin::constant(op) {
                    if let Some(res) = op.result.scalar() {
                        block_scalars.insert(res.id, value);
                    }
                    continue;
                }
                if let OperationKind::AtomicAccess {
                    place, path, event, ..
                } = &op.kind
                    && let Some(origins) = place_origin.get(place)
                {
                    // A fetch-add/sub/or/xor with a known zero operand is a no-op
                    // that cannot wake a waiter, so only non-zero literal operands
                    // qualify as enabling writes.
                    let is_enabling_write = match event {
                        AtomicAccessEvent::Store { .. } | AtomicAccessEvent::Swap { .. } => true,
                        AtomicAccessEvent::ReadModifyWrite {
                            operation:
                                terminal_psi::AtomicReadModifyWrite::FetchAdd
                                | terminal_psi::AtomicReadModifyWrite::FetchSub
                                | terminal_psi::AtomicReadModifyWrite::FetchOr
                                | terminal_psi::AtomicReadModifyWrite::FetchXor,
                            operand,
                            ..
                        } => block_scalars.get(operand).is_some_and(|s| {
                            !matches!(
                                s,
                                super::Scalar::Integer {
                                    value: semantic_vocabulary::IntegerValue::Unsigned(0)
                                        | semantic_vocabulary::IntegerValue::Signed(0),
                                    ..
                                } | super::Scalar::Boolean(false)
                            )
                        }),
                        _ => false,
                    };
                    if is_enabling_write {
                        for (p, pref) in origins {
                            let Some(full_path) = append_path(pref, path) else {
                                continue;
                            };
                            if let Some(existing) = mutated
                                .iter_mut()
                                .find(|(ep, epath, _)| ep == p && *epath == full_path)
                            {
                                existing.2 = existing.2.max(op_state);
                            } else {
                                mutated.push((*p, full_path, op_state));
                            }
                        }
                    }
                    if op_state == ReachState::WaitGated
                        && matches!(
                            event,
                            AtomicAccessEvent::Load { .. }
                                | AtomicAccessEvent::CompareExchange { .. }
                                | AtomicAccessEvent::CompareExchangeOnce { .. }
                        )
                    {
                        for (p, pref) in origins {
                            let Some(full_path) = append_path(pref, path) else {
                                continue;
                            };
                            let entry_path = (*p, full_path);
                            if !blocked_wait_fields.contains(&entry_path) {
                                blocked_wait_fields.push(entry_path);
                            }
                        }
                    }
                }
                if let Some(call) = op.declared_invocation() {
                    queue_call(call.callee, call.structural_arguments, op_state);
                }
                if matches!(op.kind, OperationKind::TrappingInteger { .. }) {
                    if op_state == ReachState::EntryMust {
                        op_state = ReachState::Conditional;
                    }
                } else if op_state == ReachState::EntryMust && op_may_block(module, op, boundary) {
                    op_state = ReachState::WaitGated;
                }
            }
            if let Some((_, call)) = block.terminator.declared_invocation() {
                queue_call(call.callee, call.structural_arguments, op_state);
            }
        }
    }
    (mutated, blocked_wait_fields)
}

fn record_origins(
    place_origin: &mut Facts<PlaceId, Vec<ParamPath>>,
    place: PlaceId,
    incoming: &[ParamPath],
    changed: &mut bool,
) {
    if incoming.is_empty() {
        return;
    }
    let entry = place_origin.get_or_insert_with(place, Vec::new);
    for p in incoming {
        if !entry.contains(p) {
            entry.push(p.clone());
            *changed = true;
        }
    }
}

fn project_origins_into(
    origins: &[ParamPath],
    suffix: &[terminal_psi::StructuralPathSegment],
    out: &mut Vec<ParamPath>,
) {
    out.clear();
    if suffix.is_empty() {
        out.extend(origins.iter().cloned());
    } else {
        out.extend(
            origins
                .iter()
                .map(|(p, pref)| (*p, append_normalized(pref, suffix))),
        );
    }
}

fn propagate_edge_origins(
    machine: &TerminalMachine,
    block_reach: &BlockReachTable,
    place_origin: &mut Facts<PlaceId, Vec<ParamPath>>,
    projected_buf: &mut Vec<ParamPath>,
    target: &BlockId,
    structural_arguments: &[StructuralArgument],
    changed: &mut bool,
) {
    let Some(dest_idx) = block_reach.lookup(*target) else {
        return;
    };
    let dest = &machine.blocks[dest_idx];
    for (formal, arg) in dest.structural_parameters.iter().zip(structural_arguments) {
        if arg.access != StructuralAccess::Owned
            && let Some(suffix) = normalize_path(&arg.path)
            && let Some(origins) = place_origin.get(&arg.place)
        {
            project_origins_into(origins, &suffix, projected_buf);
            record_origins(place_origin, formal.place, projected_buf, changed);
        }
    }
}

#[cfg(test)]
#[path = "async_workers_tests.rs"]
mod tests;

#[cfg(test)]
mod block_reach_table_tests {
    use super::*;

    fn bid(id: u64) -> BlockId {
        BlockId::new(id).expect("non-zero block id")
    }

    #[test]
    fn block_reach_table_lookup_contiguous_and_sparse() {
        let mut ids: Vec<BlockId> = (10..50).map(bid).collect();
        let contig = BlockReachTable::from_block_ids(ids.iter().copied());
        assert_eq!(contig.contiguous_base, Some(10));
        assert!(contig.index.is_empty());
        assert_eq!(contig.lookup(bid(10)), Some(0));
        assert_eq!(contig.lookup(bid(49)), Some(39));
        assert_eq!(contig.lookup(bid(9)), None);
        assert_eq!(contig.lookup(bid(50)), None);

        // Non-contiguous IDs fall back cleanly to sorted binary search.
        ids[5] = bid(1000);
        let sparse = BlockReachTable::from_block_ids(ids.iter().copied());
        assert_eq!(sparse.contiguous_base, None);
        assert_eq!(sparse.lookup(bid(1000)), Some(5));
        assert_eq!(sparse.lookup(bid(15)), None);
        assert_eq!(sparse.lookup(bid(49)), Some(39));

        // Empty table fails closed on any lookup.
        let empty = BlockReachTable::from_block_ids(std::iter::empty());
        assert_eq!(empty.contiguous_base, None);
        assert_eq!(empty.lookup(bid(1)), None);
    }
}
