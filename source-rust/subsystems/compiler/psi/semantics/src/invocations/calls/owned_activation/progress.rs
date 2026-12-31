// Infers a prepared worker's reachable pause protocols and proves per-step progress by checking that every unranked CFG or call-graph cycle crosses an owned-activation park.

use arena::{IdSet, IdTable};
use language_core::sealed_intrinsics::ActivationOperation;
use semantic_vocabulary::{BlockId, BoundaryMachineId, MachineId, OperationId, Termination};
use terminal_psi::{
    CheckedBoundaryExecution, OperationKind, TargetMachineCallable, TerminalIdentityIndex,
    TerminalMachine, TerminalModule, Terminator,
};

use super::lease::{LeaseMode, lease_park_shape};
use super::park_shape;

/// One typed pause protocol reachable from a prepared worker.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PauseProtocolKind {
    Reply {
        reply: TerminalIdentityIndex,
    },
    Lease {
        mode: LeaseMode,
        payload: TerminalIdentityIndex,
        reply: TerminalIdentityIndex,
    },
}

/// One reachable park site inside a prepared worker's call graph.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PauseSite {
    pub machine: MachineId,
    pub operation: OperationId,
    pub protocol: PauseProtocolKind,
}

/// The inferred pause-protocol summary of a prepared worker.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PauseProtocolSummary {
    pub sites: Vec<PauseSite>, // Every reachable park call site across the worker's call graph.
    pub protocols: Vec<PauseProtocolKind>, // Sorted, deduplicated set of distinct pause protocols exposed by `sites`.
}

fn park_protocol(
    module: &TerminalModule,
    boundary_id: semantic_vocabulary::BoundaryMachineId,
) -> Result<Option<PauseProtocolKind>, &'static str> {
    let boundary = module
        .boundary_machine(boundary_id)
        .ok_or("worker calls an absent boundary machine")?;
    let Some(declaration) = boundary.declaration.as_ref() else {
        return Ok(None);
    };
    Ok(match declaration.execution {
        CheckedBoundaryExecution::OwnedActivation(ActivationOperation::Park) => {
            let shape = park_shape(module, boundary)?;
            Some(PauseProtocolKind::Reply { reply: shape.reply })
        }
        CheckedBoundaryExecution::OwnedActivation(
            ActivationOperation::ParkShared | ActivationOperation::ParkMutable,
        ) => {
            let shape = lease_park_shape(module, boundary)?;
            Some(PauseProtocolKind::Lease {
                mode: shape.mode,
                payload: shape.payload,
                reply: shape.reply,
            })
        }
        _ => None,
    })
}

fn for_each_callable_target(
    module: &TerminalModule,
    contract: semantic_vocabulary::CallableContractId,
    mut visit: impl FnMut(MachineId),
) -> Result<(), &'static str> {
    let mut found = false;
    for descriptor in &module.execution.callables.descriptors {
        if descriptor.contract == contract {
            found = true;
            visit(descriptor.machine);
        }
    }
    if !found {
        return Err("prepared worker has no checked descriptor for its callable argument");
    }
    Ok(())
}

fn reachable_machines(
    module: &TerminalModule,
    entry_machine: MachineId,
) -> Result<Vec<MachineId>, &'static str> {
    let mut seen = IdSet::<MachineId>::new();
    let mut visited = Vec::<MachineId>::new();
    let mut queue = vec![entry_machine];
    while let Some(id) = queue.pop() {
        if !seen.insert(id) {
            continue;
        }
        visited.push(id);
        let body = module
            .machine(id)
            .ok_or("prepared worker references an absent machine")?;
        let body_ref =
            crate::module_analyses::body_cursor::MachineBodyRef::from_machine_in(module, body);
        for block_slot in 0..body_ref.len() {
            for op_index in 0..body_ref.block_op_count(block_slot) {
                let operation = body_ref.op_at(block_slot, op_index);
                if let Some(call) = operation.declared_invocation() {
                    if let TargetMachineCallable::Machine(callee) = call.callee {
                        queue.push(callee);
                    }
                } else if let OperationKind::CallMachine { contract, .. } = operation.kind {
                    for_each_callable_target(module, contract, |callee| queue.push(callee))?;
                }
            }
            if let Terminator::InvokeNoNormal { callee, .. } = &*body_ref.terminator_at(block_slot)
            {
                queue.push(*callee);
            }
        }
    }
    visited.sort_unstable();
    Ok(visited)
}

fn machine_may_return(reachable: &[MachineId], may_return: &[bool], id: MachineId) -> bool {
    reachable
        .binary_search(&id)
        .ok()
        .is_some_and(|machine_index| may_return[machine_index])
}

fn infer_pause_protocol_from_bodies(
    module: &TerminalModule,
    bodies: &[&TerminalMachine],
) -> Result<(PauseProtocolSummary, IdSet<BoundaryMachineId>), &'static str> {
    let mut sites = Vec::new();
    let mut protocols = Vec::new();
    let mut park_boundaries = IdSet::<BoundaryMachineId>::new();
    for &body in bodies {
        let body_ref =
            crate::module_analyses::body_cursor::MachineBodyRef::from_machine_in(module, body);
        for block_slot in 0..body_ref.len() {
            for op_index in 0..body_ref.block_op_count(block_slot) {
                let operation = body_ref.op_at(block_slot, op_index);
                let Some(call) = operation.declared_invocation() else {
                    continue;
                };
                if let TargetMachineCallable::Boundary(boundary_id) = call.callee
                    && let Some(protocol) = park_protocol(module, boundary_id)?
                {
                    park_boundaries.insert(boundary_id);
                    sites.push(PauseSite {
                        machine: body.id,
                        operation: operation.id,
                        protocol,
                    });
                    protocols.push(protocol);
                }
            }
        }
    }
    protocols.sort_unstable();
    protocols.dedup();
    Ok((PauseProtocolSummary { sites, protocols }, park_boundaries))
}

enum BlockLookup {
    Dense(IdTable<BlockId, Option<usize>>), // Used when block IDs fit within `4 * block_count` (min 64) for O(1) indexing.
    Sorted(Vec<(BlockId, usize)>), // Fallback for sparse block IDs; queried by binary search.
}

impl BlockLookup {
    fn new(body: crate::module_analyses::body_cursor::MachineBodyRef<'_>) -> Self {
        let mut rows: Vec<(BlockId, usize)> = (0..body.len())
            .map(|index| (body.block_id(index), index))
            .collect();
        if let Ok(table) = IdTable::from_rows_with_gaps(
            rows.iter().map(|&(id, index)| (id, Some(index))),
            rows.len().saturating_mul(4).max(64),
        ) {
            return Self::Dense(table);
        }
        rows.sort_by_key(|&(id, _)| id);
        rows.dedup_by_key(|(id, _)| *id);
        Self::Sorted(rows)
    }

    fn get(&self, id: BlockId) -> Option<usize> {
        match self {
            Self::Dense(table) => table.get(id).copied().flatten(),
            Self::Sorted(rows) => rows
                .binary_search_by_key(&id, |&(key, _)| key)
                .ok()
                .map(|entry_index| rows[entry_index].1),
        }
    }
}

/// Verify that every step of `entry_machine` (from entry or from resuming any
/// park) reaches a stop (return, covered crash, or owned-activation park) in
/// finite steps, and return its inferred pause-protocol summary.
pub fn verify_per_step_progress(
    module: &TerminalModule,
    entry_machine: MachineId,
) -> Result<PauseProtocolSummary, &'static str> {
    let reachable = reachable_machines(module, entry_machine)?;
    let mut bodies = Vec::with_capacity(reachable.len());
    for &id in &reachable {
        bodies.push(
            module
                .machine(id)
                .ok_or("prepared worker references an absent machine")?,
        );
    }
    let (summary, park_boundaries) = infer_pause_protocol_from_bodies(module, &bodies)?;

    let mut all_terminate = true;
    for &body in &bodies {
        if body.contract.termination != Termination::Terminates {
            all_terminate = false;
        }
        let body_ref =
            crate::module_analyses::body_cursor::MachineBodyRef::from_machine_in(module, body);
        for block_slot in 0..body_ref.len() {
            for op_index in 0..body_ref.block_op_count(block_slot) {
                let operation = body_ref.op_at(block_slot, op_index);
                if let Some(call) = operation.declared_invocation()
                    && let TargetMachineCallable::Boundary(boundary_id) = call.callee
                {
                    let boundary = module
                        .boundary_machine(boundary_id)
                        .ok_or("worker calls an absent boundary machine")?;
                    if !park_boundaries.contains(boundary_id) && !boundary.unconditional_termination
                    {
                        return Err(
                            "worker calls a non-terminating boundary operation without parking; per-step progress is not proved",
                        );
                    }
                }
            }
            if let Terminator::ExternalCompletion { boundary, .. } =
                &*body_ref.terminator_at(block_slot)
            {
                let declaration = module
                    .boundary_machine(*boundary)
                    .ok_or("worker transfers to an absent boundary machine")?;
                if !declaration.unconditional_termination {
                    return Err(
                        "worker transfers to a non-terminating boundary operation; per-step progress is not proved",
                    );
                }
            }
        }
    }
    if all_terminate {
        return Ok(summary);
    }

    let block_indices: Vec<BlockLookup> = bodies
        .iter()
        .map(|body| {
            BlockLookup::new(
                crate::module_analyses::body_cursor::MachineBodyRef::from_machine_in(module, body),
            )
        })
        .collect();

    // 1. Monotone fixed point: which reachable machines may reach a normal
    //    Return terminator without crossing any owned-activation park?
    //    Use a reverse-caller CSR worklist so only callers of newly-returning
    //    callees are re-evaluated.
    let may_return = solve_may_return_worklist(
        module,
        &bodies,
        &block_indices,
        &park_boundaries,
        &reachable,
    )?;

    // 2. Intra-machine step-cut CFG cycle check: for any machine that did not
    //    already prove whole-machine termination, every CFG cycle must cross a
    //    park or a call that always parks before returning.
    for (body_index, &body) in bodies.iter().enumerate() {
        if body.contract.termination == Termination::Terminates {
            continue;
        }
        if has_step_cut_cfg_cycle(
            module,
            body,
            &block_indices[body_index],
            &park_boundaries,
            &reachable,
            &may_return,
        )? {
            return Err(
                "worker has an unranked cycle that does not park; per-step progress is not proved",
            );
        }
    }

    // 3. Inter-machine step-cut call graph cycle check: any cycle of calls
    //    reachable from entry without crossing a park must consist exclusively
    //    of machines whose whole-machine termination was already proved.
    let mut call_edge_offsets = Vec::with_capacity(reachable.len() + 1);
    let mut call_edge_targets = Vec::new();
    for (body_index, &body) in bodies.iter().enumerate() {
        call_edge_offsets.push(call_edge_targets.len());
        step_cut_entry_callees_into(
            module,
            body,
            &block_indices[body_index],
            &park_boundaries,
            &reachable,
            &may_return,
            &mut call_edge_targets,
        )?;
    }
    call_edge_offsets.push(call_edge_targets.len());
    let unranked_flags: Vec<bool> = bodies
        .iter()
        .map(|body| body.contract.termination != Termination::Terminates)
        .collect();
    if has_unranked_call_cycle_scc(&unranked_flags, &call_edge_offsets, &call_edge_targets) {
        return Err(
            "worker has an unranked recursive cycle that does not park; per-step progress is not proved",
        );
    }

    Ok(summary)
}

/// Returns `true` if `block` stops the current step before reaching its
/// terminator (either via a direct park boundary call or a call to a machine
/// that cannot return without parking).
fn block_stops_before_terminator(
    module: &TerminalModule,
    block: &terminal_psi::Block,
    park_boundaries: &IdSet<BoundaryMachineId>,
    reachable: &[MachineId],
    may_return: &[bool],
) -> Result<bool, &'static str> {
    for operation in &block.operations {
        if let Some(call) = operation.declared_invocation() {
            match call.callee {
                TargetMachineCallable::Boundary(boundary_id) => {
                    if park_boundaries.contains(boundary_id) {
                        return Ok(true);
                    }
                }
                TargetMachineCallable::Machine(callee) => {
                    if !machine_may_return(reachable, may_return, callee) {
                        return Ok(true);
                    }
                }
            }
        } else if let OperationKind::CallMachine { contract, .. } = operation.kind {
            let mut any_returns = false;
            for_each_callable_target(module, contract, |callee| {
                if machine_may_return(reachable, may_return, callee) {
                    any_returns = true;
                }
            })?;
            if !any_returns {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

fn machine_may_return_without_parking(
    module: &TerminalModule,
    body: &TerminalMachine,
    block_index: &BlockLookup,
    park_boundaries: &IdSet<BoundaryMachineId>,
    reachable: &[MachineId],
    may_return: &[bool],
) -> Result<bool, &'static str> {
    let Some(entry) = block_index.get(body.entry) else {
        return Ok(false);
    };
    let body_ref =
        crate::module_analyses::body_cursor::MachineBodyRef::from_machine_in(module, body);
    let mut visited = vec![false; body_ref.len()];
    let mut stack = vec![entry];
    while let Some(current_block_index) = stack.pop() {
        if visited[current_block_index] {
            continue;
        }
        visited[current_block_index] = true;
        let block = body_ref.block_at(current_block_index);
        if block_stops_before_terminator(module, &block, park_boundaries, reachable, may_return)? {
            continue;
        }
        match &block.terminator {
            Terminator::Return { .. }
            | Terminator::ReturnUnit { .. }
            | Terminator::ReturnStructural { .. } => return Ok(true),
            _ => {
                for (_, successor) in block.terminator.successor_edge_iter() {
                    if let Some(next) = block_index.get(successor) {
                        stack.push(next);
                    }
                }
            }
        }
    }
    Ok(false)
}

/// Every park-free intra-machine CFG cycle traverses only blocks that do not
/// stop before their terminator, so cutting outgoing edges on stopping blocks
/// is isomorphic to the `in`/`out` split graph with half the nodes.
fn has_step_cut_cfg_cycle(
    module: &TerminalModule,
    body: &TerminalMachine,
    block_index: &BlockLookup,
    park_boundaries: &IdSet<BoundaryMachineId>,
    reachable: &[MachineId],
    may_return: &[bool],
) -> Result<bool, &'static str> {
    let body_ref =
        crate::module_analyses::body_cursor::MachineBodyRef::from_machine_in(module, body);
    let block_count = body_ref.len();
    let mut succ_offsets = Vec::with_capacity(block_count + 1);
    let mut succ_targets = Vec::with_capacity(block_count.saturating_mul(2));
    for block_slot in 0..block_count {
        let block = body_ref.block_at(block_slot);
        succ_offsets.push(succ_targets.len());
        if block_stops_before_terminator(module, &block, park_boundaries, reachable, may_return)? {
            continue;
        }
        for (_, successor) in block.terminator.successor_edge_iter() {
            if let Some(next_block) = block_index.get(successor) {
                succ_targets.push(next_block);
            }
        }
    }
    succ_offsets.push(succ_targets.len());
    Ok(graph_has_cycle_csr(
        block_count,
        &succ_offsets,
        &succ_targets,
    ))
}

/// Collect every machine callable from `body.entry` without crossing a park
/// (including a machine whose call itself stops the current step) into `out_targets`.
fn step_cut_entry_callees_into(
    module: &TerminalModule,
    body: &TerminalMachine,
    block_index: &BlockLookup,
    park_boundaries: &IdSet<BoundaryMachineId>,
    reachable: &[MachineId],
    may_return: &[bool],
    out_targets: &mut Vec<usize>,
) -> Result<(), &'static str> {
    let Some(entry) = block_index.get(body.entry) else {
        return Ok(());
    };
    let start_len = out_targets.len();
    let body_ref =
        crate::module_analyses::body_cursor::MachineBodyRef::from_machine_in(module, body);
    let mut visited = vec![false; body_ref.len()];
    let mut stack = vec![entry];
    let mut seen_callees = vec![false; reachable.len()];
    let mut push_callee = |callee: MachineId| {
        if let Ok(callee_index) = reachable.binary_search(&callee)
            && !seen_callees[callee_index]
        {
            seen_callees[callee_index] = true;
            out_targets.push(callee_index);
        }
    };
    while let Some(current_block_index) = stack.pop() {
        if visited[current_block_index] {
            continue;
        }
        visited[current_block_index] = true;
        let block = body_ref.block_at(current_block_index);
        let mut stopped = false;
        for operation in &block.operations {
            if let Some(call) = operation.declared_invocation() {
                match call.callee {
                    TargetMachineCallable::Boundary(boundary_id) => {
                        if park_boundaries.contains(boundary_id) {
                            stopped = true;
                            break;
                        }
                    }
                    TargetMachineCallable::Machine(callee) => {
                        push_callee(callee);
                        if !machine_may_return(reachable, may_return, callee) {
                            stopped = true;
                            break;
                        }
                    }
                }
            } else if let OperationKind::CallMachine { contract, .. } = operation.kind {
                let mut any_returns = false;
                for_each_callable_target(module, contract, |callee| {
                    push_callee(callee);
                    if machine_may_return(reachable, may_return, callee) {
                        any_returns = true;
                    }
                })?;
                if !any_returns {
                    stopped = true;
                    break;
                }
            }
        }
        if stopped {
            continue;
        }
        if let Terminator::InvokeNoNormal { callee, .. } = &block.terminator {
            push_callee(*callee);
        }
        for (_, successor) in block.terminator.successor_edge_iter() {
            if let Some(next) = block_index.get(successor) {
                stack.push(next);
            }
        }
    }
    out_targets[start_len..].sort_unstable();
    Ok(())
}

fn solve_may_return_worklist(
    module: &TerminalModule,
    bodies: &[&TerminalMachine],
    block_indices: &[BlockLookup],
    park_boundaries: &IdSet<BoundaryMachineId>,
    reachable: &[MachineId],
) -> Result<Vec<bool>, &'static str> {
    let machine_count = bodies.len();
    let mut may_return = vec![false; machine_count];
    if machine_count == 0 {
        return Ok(may_return);
    }

    // Build reverse-caller CSR (`callee_idx -> caller_indices`) once across all call operations.
    let mut reverse_edges: Vec<(usize, usize)> = Vec::new();
    let mut seen_callee = vec![false; machine_count];
    let mut touched_callees: Vec<usize> = Vec::new();
    for (caller_idx, &body) in bodies.iter().enumerate() {
        let body_ref =
            crate::module_analyses::body_cursor::MachineBodyRef::from_machine_in(module, body);
        for block_slot in 0..body_ref.len() {
            for op_index in 0..body_ref.block_op_count(block_slot) {
                let operation = body_ref.op_at(block_slot, op_index);
                if let Some(call) = operation.declared_invocation() {
                    if let TargetMachineCallable::Machine(callee) = call.callee
                        && let Ok(callee_idx) = reachable.binary_search(&callee)
                        && !seen_callee[callee_idx]
                    {
                        seen_callee[callee_idx] = true;
                        touched_callees.push(callee_idx);
                    }
                } else if let OperationKind::CallMachine { contract, .. } = operation.kind {
                    for_each_callable_target(module, contract, |callee| {
                        if let Ok(callee_idx) = reachable.binary_search(&callee)
                            && !seen_callee[callee_idx]
                        {
                            seen_callee[callee_idx] = true;
                            touched_callees.push(callee_idx);
                        }
                    })?;
                }
            }
        }
        for callee_idx in touched_callees.drain(..) {
            seen_callee[callee_idx] = false;
            if callee_idx != caller_idx {
                reverse_edges.push((callee_idx, caller_idx));
            }
        }
    }

    let mut caller_counts = vec![0usize; machine_count];
    for &(callee_idx, _) in &reverse_edges {
        caller_counts[callee_idx] += 1;
    }
    let mut caller_offsets = Vec::with_capacity(machine_count + 1);
    let mut running_offset = 0usize;
    for &count in &caller_counts {
        caller_offsets.push(running_offset);
        running_offset += count;
    }
    caller_offsets.push(running_offset);
    let mut caller_targets = vec![0usize; running_offset];
    let mut write_cursors = caller_offsets[..machine_count].to_vec();
    for &(callee_idx, caller_idx) in &reverse_edges {
        let cursor = write_cursors[callee_idx];
        caller_targets[cursor] = caller_idx;
        write_cursors[callee_idx] = cursor + 1;
    }

    // Initial pass seeds all machines that can already reach Return without callee returns.
    let mut worklist: Vec<usize> = Vec::new();
    for (machine_idx, &body) in bodies.iter().enumerate() {
        if machine_may_return_without_parking(
            module,
            body,
            &block_indices[machine_idx],
            park_boundaries,
            reachable,
            &may_return,
        )? {
            may_return[machine_idx] = true;
            worklist.push(machine_idx);
        }
    }

    let mut head_index = 0usize;
    while head_index < worklist.len() {
        let callee_idx = worklist[head_index];
        head_index += 1;
        for &caller_idx in
            &caller_targets[caller_offsets[callee_idx]..caller_offsets[callee_idx + 1]]
        {
            if !may_return[caller_idx]
                && machine_may_return_without_parking(
                    module,
                    bodies[caller_idx],
                    &block_indices[caller_idx],
                    park_boundaries,
                    reachable,
                    &may_return,
                )?
            {
                may_return[caller_idx] = true;
                worklist.push(caller_idx);
            }
        }
    }

    Ok(may_return)
}

/// Detect whether any cycle in the CSR call graph contains at least one machine
/// whose whole-machine termination is not guaranteed, using O(M + E) iterative Tarjan SCC.
fn has_unranked_call_cycle_scc(
    unranked: &[bool],
    edge_offsets: &[usize],
    edge_targets: &[usize],
) -> bool {
    let node_count = unranked.len();
    if node_count == 0 {
        return false;
    }
    let mut disc = vec![0usize; node_count];
    let mut low = vec![0usize; node_count];
    let mut on_stack = vec![false; node_count];
    let mut tarjan_stack: Vec<usize> = Vec::with_capacity(node_count);
    let mut dfs_stack: Vec<(usize, usize)> = Vec::with_capacity(node_count);
    let mut next_disc = 1usize;

    for start_node in 0..node_count {
        if disc[start_node] != 0 {
            continue;
        }
        disc[start_node] = next_disc;
        low[start_node] = next_disc;
        next_disc += 1;
        on_stack[start_node] = true;
        tarjan_stack.push(start_node);
        dfs_stack.push((start_node, edge_offsets[start_node]));

        while let Some((node, edge_cursor)) = dfs_stack.last_mut() {
            let current = *node;
            let edge_end = edge_offsets[current + 1];
            if *edge_cursor < edge_end {
                let target = edge_targets[*edge_cursor];
                *edge_cursor += 1;
                if disc[target] == 0 {
                    disc[target] = next_disc;
                    low[target] = next_disc;
                    next_disc += 1;
                    on_stack[target] = true;
                    tarjan_stack.push(target);
                    dfs_stack.push((target, edge_offsets[target]));
                } else if on_stack[target] && disc[target] < low[current] {
                    low[current] = disc[target];
                }
            } else {
                dfs_stack.pop();
                if let Some(&(parent, _)) = dfs_stack.last()
                    && low[current] < low[parent]
                {
                    low[parent] = low[current];
                }
                if low[current] == disc[current] {
                    let mut scc_size = 0usize;
                    let mut scc_has_unranked = false;
                    while let Some(member) = tarjan_stack.pop() {
                        on_stack[member] = false;
                        scc_size += 1;
                        if unranked[member] {
                            scc_has_unranked = true;
                        }
                        if member == current {
                            break;
                        }
                    }
                    if scc_has_unranked {
                        if scc_size >= 2 {
                            return true;
                        }
                        let has_self_loop =
                            edge_targets[edge_offsets[current]..edge_end].contains(&current);
                        if has_self_loop {
                            return true;
                        }
                    }
                }
            }
        }
    }
    false
}

fn graph_has_cycle_csr(node_count: usize, edge_offsets: &[usize], edge_targets: &[usize]) -> bool {
    // Iterative 3-color DFS (0 = unvisited, 1 = active, 2 = finished).
    let mut color = vec![0u8; node_count];
    let mut stack = Vec::<(usize, usize)>::new();
    for start in 0..node_count {
        if color[start] != 0 {
            continue;
        }
        color[start] = 1;
        stack.push((start, edge_offsets[start]));
        while let Some((node, edge_cursor)) = stack.last_mut() {
            let current = *node;
            if *edge_cursor < edge_offsets[current + 1] {
                let next = edge_targets[*edge_cursor];
                *edge_cursor += 1;
                match color[next] {
                    0 => {
                        color[next] = 1;
                        stack.push((next, edge_offsets[next]));
                    }
                    1 => return true,
                    _ => {}
                }
            } else {
                color[current] = 2;
                stack.pop();
            }
        }
    }
    false
}

#[cfg(test)]
mod scc_and_csr_cycle_tests {
    use super::{graph_has_cycle_csr, has_unranked_call_cycle_scc};

    #[test]
    fn tarjan_unranked_call_cycle_handles_ranked_cycles_unranked_cycles_and_self_loops() {
        // 0 (ranked) <-> 1 (ranked) -> 2 (unranked) -> 3 (ranked) -> 4 (unranked) (acyclic after 0<->1)
        let offsets = [0usize, 1, 3, 4, 5, 5];
        let targets = [1usize, 0, 2, 3, 4];
        let unranked_ok = [false, false, true, false, true];
        assert!(!has_unranked_call_cycle_scc(
            &unranked_ok,
            &offsets,
            &targets
        ));

        // Making node 1 unranked turns 0 <-> 1 into an unranked cycle.
        let unranked_bad_scc = [false, true, true, false, true];
        assert!(has_unranked_call_cycle_scc(
            &unranked_bad_scc,
            &offsets,
            &targets
        ));

        // Self-loop on unranked node 2 is detected; self-loop on ranked node 2 is allowed.
        let self_offsets = [0usize, 1, 2, 3];
        let self_targets = [1usize, 2, 2];
        assert!(has_unranked_call_cycle_scc(
            &[false, false, true],
            &self_offsets,
            &self_targets
        ));
        assert!(!has_unranked_call_cycle_scc(
            &[false, false, false],
            &self_offsets,
            &self_targets
        ));
    }

    #[test]
    fn csr_cfg_cycle_distinguishes_diamond_dag_from_backedge() {
        // Diamond DAG: 0 -> {1, 2}, 1 -> 3, 2 -> 3.
        assert!(!graph_has_cycle_csr(4, &[0, 2, 3, 4, 4], &[1, 2, 3, 3]));
        // Loop backedge: 0 -> 1, 1 -> {2, 3}, 2 -> 1.
        assert!(graph_has_cycle_csr(4, &[0, 1, 3, 4, 4], &[1, 2, 3, 1]));
    }
}
