//! Pause-protocol inference and per-step progress verification for owned
//! activations.
//!
//! A prepared worker may only park through the sealed owned-activation park
//! boundaries (`park`, `park_shared`, `park_mutable`). Its reachable call graph
//! therefore determines the exact set of pause protocols it can expose, and
//! cutting that graph at every park proves whether each `step_fixed_progress`
//! invocation reaches a stop (return, covered crash, or park) in finite steps.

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
    pub sites: Vec<PauseSite>,
    pub protocols: Vec<PauseProtocolKind>,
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
    match declaration.execution {
        CheckedBoundaryExecution::OwnedActivation(ActivationOperation::Park) => {
            let shape = park_shape(module, boundary)?;
            Ok(Some(PauseProtocolKind::Reply { reply: shape.reply }))
        }
        CheckedBoundaryExecution::OwnedActivation(
            ActivationOperation::ParkShared | ActivationOperation::ParkMutable,
        ) => {
            let shape = lease_park_shape(module, boundary)?;
            Ok(Some(PauseProtocolKind::Lease {
                mode: shape.mode,
                payload: shape.payload,
                reply: shape.reply,
            }))
        }
        _ => Ok(None),
    }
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
        for block in &body.blocks {
            for op in &block.operations {
                if let Some(call) = op.declared_invocation() {
                    if let TargetMachineCallable::Machine(callee) = call.callee {
                        queue.push(callee);
                    }
                } else if let OperationKind::CallMachine { contract, .. } = op.kind {
                    for_each_callable_target(module, contract, |callee| queue.push(callee))?;
                }
            }
            if let Terminator::InvokeNoNormal { callee, .. } = &block.terminator {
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
        .is_some_and(|idx| may_return[idx])
}

fn infer_pause_protocol_from_bodies(
    module: &TerminalModule,
    bodies: &[&TerminalMachine],
) -> Result<(PauseProtocolSummary, IdSet<BoundaryMachineId>), &'static str> {
    let mut sites = Vec::new();
    let mut protocols = Vec::new();
    let mut park_boundaries = IdSet::<BoundaryMachineId>::new();
    for &body in bodies {
        for block in &body.blocks {
            for op in &block.operations {
                let Some(call) = op.declared_invocation() else {
                    continue;
                };
                if let TargetMachineCallable::Boundary(boundary_id) = call.callee
                    && let Some(protocol) = park_protocol(module, boundary_id)?
                {
                    park_boundaries.insert(boundary_id);
                    sites.push(PauseSite {
                        machine: body.id,
                        operation: op.id,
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
    Dense(IdTable<BlockId, Option<usize>>),
    Sorted(Vec<(BlockId, usize)>),
}

impl BlockLookup {
    fn new(body: &TerminalMachine) -> Self {
        let mut rows: Vec<(BlockId, usize)> = body
            .blocks
            .iter()
            .enumerate()
            .map(|(index, block)| (block.id, index))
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
                .map(|pos| rows[pos].1),
        }
    }
}

/// Infer every pause protocol reachable from `entry_machine`.
pub fn infer_pause_protocol(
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
    let (summary, _) = infer_pause_protocol_from_bodies(module, &bodies)?;
    Ok(summary)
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
        for block in &body.blocks {
            for op in &block.operations {
                if let Some(call) = op.declared_invocation()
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
            if let Terminator::ExternalCompletion { boundary, .. } = &block.terminator {
                let decl = module
                    .boundary_machine(*boundary)
                    .ok_or("worker transfers to an absent boundary machine")?;
                if !decl.unconditional_termination {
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

    let block_indices: Vec<BlockLookup> =
        bodies.iter().map(|body| BlockLookup::new(body)).collect();

    // 1. Monotone fixed point: which reachable machines may reach a normal
    //    Return terminator without crossing any owned-activation park?
    let mut may_return = vec![false; reachable.len()];
    loop {
        let mut changed = false;
        for (idx, &body) in bodies.iter().enumerate() {
            if may_return[idx] {
                continue;
            }
            if machine_may_return_without_parking(
                module,
                body,
                &block_indices[idx],
                &park_boundaries,
                &reachable,
                &may_return,
            )? {
                may_return[idx] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    // 2. Intra-machine step-cut CFG cycle check: for any machine that did not
    //    already prove whole-machine termination, every CFG cycle must cross a
    //    park or a call that always parks before returning.
    for (idx, &body) in bodies.iter().enumerate() {
        if body.contract.termination == Termination::Terminates {
            continue;
        }
        if has_step_cut_cfg_cycle(
            module,
            body,
            &block_indices[idx],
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
    let mut call_edges = Vec::with_capacity(reachable.len());
    for (idx, &body) in bodies.iter().enumerate() {
        call_edges.push(step_cut_entry_callees(
            module,
            body,
            &block_indices[idx],
            &park_boundaries,
            &reachable,
            &may_return,
        )?);
    }
    if has_unranked_call_cycle(&bodies, &call_edges) {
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
    for op in &block.operations {
        if let Some(call) = op.declared_invocation() {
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
        } else if let OperationKind::CallMachine { contract, .. } = op.kind {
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
    let mut visited = vec![false; body.blocks.len()];
    let mut stack = vec![entry];
    while let Some(idx) = stack.pop() {
        if visited[idx] {
            continue;
        }
        visited[idx] = true;
        let block = &body.blocks[idx];
        if block_stops_before_terminator(module, block, park_boundaries, reachable, may_return)? {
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
    let n = body.blocks.len();
    let mut adj = vec![Vec::<usize>::new(); n];
    for (i, block) in body.blocks.iter().enumerate() {
        if block_stops_before_terminator(module, block, park_boundaries, reachable, may_return)? {
            continue;
        }
        for (_, successor) in block.terminator.successor_edge_iter() {
            if let Some(next) = block_index.get(successor) {
                adj[i].push(next);
            }
        }
    }
    Ok(graph_has_cycle(&adj))
}

/// Collect every machine callable from `body.entry` without crossing a park
/// (including a machine whose call itself stops the current step).
fn step_cut_entry_callees(
    module: &TerminalModule,
    body: &TerminalMachine,
    block_index: &BlockLookup,
    park_boundaries: &IdSet<BoundaryMachineId>,
    reachable: &[MachineId],
    may_return: &[bool],
) -> Result<Vec<usize>, &'static str> {
    let Some(entry) = block_index.get(body.entry) else {
        return Ok(Vec::new());
    };
    let mut visited = vec![false; body.blocks.len()];
    let mut stack = vec![entry];
    let mut seen_callees = vec![false; reachable.len()];
    let mut callees = Vec::<usize>::new();
    let mut push_callee = |callee: MachineId| {
        if let Ok(idx) = reachable.binary_search(&callee)
            && !seen_callees[idx]
        {
            seen_callees[idx] = true;
            callees.push(idx);
        }
    };
    while let Some(idx) = stack.pop() {
        if visited[idx] {
            continue;
        }
        visited[idx] = true;
        let block = &body.blocks[idx];
        let mut stopped = false;
        for op in &block.operations {
            if let Some(call) = op.declared_invocation() {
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
            } else if let OperationKind::CallMachine { contract, .. } = op.kind {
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
    callees.sort_unstable();
    Ok(callees)
}

/// Detect whether any cycle in `call_edges` contains at least one machine whose
/// whole-machine termination is not guaranteed.
fn has_unranked_call_cycle(bodies: &[&TerminalMachine], call_edges: &[Vec<usize>]) -> bool {
    let n = bodies.len();
    let mut visited = vec![false; n];
    let mut stack = Vec::new();
    for (start, &body) in bodies.iter().enumerate() {
        if body.contract.termination == Termination::Terminates {
            continue;
        }
        visited.fill(false);
        stack.clear();
        stack.extend_from_slice(&call_edges[start]);
        while let Some(node) = stack.pop() {
            if node == start {
                return true;
            }
            if visited[node] {
                continue;
            }
            visited[node] = true;
            stack.extend_from_slice(&call_edges[node]);
        }
    }
    false
}

fn graph_has_cycle(adj: &[Vec<usize>]) -> bool {
    // Iterative 3-color DFS (0 = unvisited, 1 = active, 2 = finished).
    let mut color = vec![0u8; adj.len()];
    let mut stack = Vec::<(usize, usize)>::new();
    for start in 0..adj.len() {
        if color[start] != 0 {
            continue;
        }
        color[start] = 1;
        stack.push((start, 0));
        while let Some((node, edge_idx)) = stack.last_mut() {
            let current = *node;
            if *edge_idx < adj[current].len() {
                let next = adj[current][*edge_idx];
                *edge_idx += 1;
                match color[next] {
                    0 => {
                        color[next] = 1;
                        stack.push((next, 0));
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
