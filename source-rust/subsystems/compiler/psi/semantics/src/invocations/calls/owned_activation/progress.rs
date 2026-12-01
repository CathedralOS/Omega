//! Pause-protocol inference and per-step progress verification for owned
//! activations.
//!
//! A prepared worker may only park through the sealed owned-activation park
//! boundaries (`park`, `park_shared`, `park_mutable`). Its reachable call graph
//! therefore determines the exact set of pause protocols it can expose, and
//! cutting that graph at every park proves whether each `step_fixed_progress`
//! invocation reaches a stop (return, covered crash, or park) in finite steps.

use std::collections::BTreeSet;

use language_core::sealed_intrinsics::ActivationOperation;
use semantic_vocabulary::{BlockId, MachineId, OperationId, Termination};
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

fn callable_targets(
    module: &TerminalModule,
    contract: semantic_vocabulary::CallableContractId,
) -> Result<Vec<MachineId>, &'static str> {
    let targets: Vec<MachineId> = module
        .execution
        .callables
        .descriptors
        .iter()
        .filter(|descriptor| descriptor.contract == contract)
        .map(|descriptor| descriptor.machine)
        .collect();
    if targets.is_empty() {
        return Err("prepared worker has no checked descriptor for its callable argument");
    }
    Ok(targets)
}

fn reachable_machines(
    module: &TerminalModule,
    entry_machine: MachineId,
) -> Result<Vec<MachineId>, &'static str> {
    let mut visited = Vec::<MachineId>::new();
    let mut queue = vec![entry_machine];
    while let Some(id) = queue.pop() {
        let Err(at) = visited.binary_search(&id) else {
            continue;
        };
        visited.insert(at, id);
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
                    queue.extend(callable_targets(module, contract)?);
                } else if matches!(op.kind, OperationKind::CallDynamic { .. }) {
                    return Err("prepared worker has a dynamic call with no static progress bound");
                }
            }
            if let Terminator::InvokeNoNormal { callee, .. } = &block.terminator {
                queue.push(*callee);
            }
        }
    }
    Ok(visited)
}

fn machine_may_return(reachable: &[MachineId], may_return: &[bool], id: MachineId) -> bool {
    reachable
        .binary_search(&id)
        .ok()
        .is_some_and(|idx| may_return[idx])
}

/// Infer every pause protocol reachable from `entry_machine`.
pub fn infer_pause_protocol(
    module: &TerminalModule,
    entry_machine: MachineId,
) -> Result<PauseProtocolSummary, &'static str> {
    let reachable = reachable_machines(module, entry_machine)?;
    let mut sites = Vec::new();
    let mut protocols = BTreeSet::new();
    for id in reachable {
        let body = module
            .machine(id)
            .ok_or("prepared worker references an absent machine")?;
        for block in &body.blocks {
            for op in &block.operations {
                let Some(call) = op.declared_invocation() else {
                    continue;
                };
                if let TargetMachineCallable::Boundary(boundary_id) = call.callee
                    && let Some(protocol) = park_protocol(module, boundary_id)?
                {
                    sites.push(PauseSite {
                        machine: id,
                        operation: op.id,
                        protocol,
                    });
                    protocols.insert(protocol);
                }
            }
        }
    }
    Ok(PauseProtocolSummary {
        sites,
        protocols: protocols.into_iter().collect(),
    })
}

/// Verify that every step of `entry_machine` (from entry or from resuming any
/// park) reaches a stop (return, covered crash, or owned-activation park) in
/// finite steps, and return its inferred pause-protocol summary.
pub fn verify_per_step_progress(
    module: &TerminalModule,
    entry_machine: MachineId,
) -> Result<PauseProtocolSummary, &'static str> {
    let reachable = reachable_machines(module, entry_machine)?;
    let summary = infer_pause_protocol(module, entry_machine)?;

    let mut all_terminate = true;
    for &id in &reachable {
        let body = module
            .machine(id)
            .ok_or("prepared worker references an absent machine")?;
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
                    if park_protocol(module, boundary_id)?.is_none()
                        && !boundary.unconditional_termination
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

    // 1. Monotone fixed point: which reachable machines may reach a normal
    //    Return terminator without crossing any owned-activation park?
    let mut may_return = vec![false; reachable.len()];
    loop {
        let mut changed = false;
        for (idx, &id) in reachable.iter().enumerate() {
            if may_return[idx] {
                continue;
            }
            let body = module
                .machine(id)
                .ok_or("prepared worker references an absent machine")?;
            if machine_may_return_without_parking(module, body, &reachable, &may_return)? {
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
    for &id in &reachable {
        let body = module
            .machine(id)
            .ok_or("prepared worker references an absent machine")?;
        if body.contract.termination == Termination::Terminates {
            continue;
        }
        if has_step_cut_cfg_cycle(module, body, &reachable, &may_return)? {
            return Err(
                "worker has an unranked cycle that does not park; per-step progress is not proved",
            );
        }
    }

    // 3. Inter-machine step-cut call graph cycle check: any cycle of calls
    //    reachable from entry without crossing a park must consist exclusively
    //    of machines whose whole-machine termination was already proved.
    let mut call_edges = Vec::with_capacity(reachable.len());
    for &id in &reachable {
        let body = module
            .machine(id)
            .ok_or("prepared worker references an absent machine")?;
        call_edges.push(step_cut_entry_callees(
            module,
            body,
            &reachable,
            &may_return,
        )?);
    }
    if has_unranked_call_cycle(module, &reachable, &call_edges)? {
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
    reachable: &[MachineId],
    may_return: &[bool],
) -> Result<bool, &'static str> {
    for op in &block.operations {
        if let Some(call) = op.declared_invocation() {
            match call.callee {
                TargetMachineCallable::Boundary(boundary_id) => {
                    if park_protocol(module, boundary_id)?.is_some() {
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
            let targets = callable_targets(module, contract)?;
            if !targets
                .iter()
                .any(|&callee| machine_may_return(reachable, may_return, callee))
            {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

fn block_index(body: &TerminalMachine, id: BlockId) -> Option<usize> {
    body.blocks.iter().position(|block| block.id == id)
}

fn machine_may_return_without_parking(
    module: &TerminalModule,
    body: &TerminalMachine,
    reachable: &[MachineId],
    may_return: &[bool],
) -> Result<bool, &'static str> {
    let Some(entry) = block_index(body, body.entry) else {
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
        if block_stops_before_terminator(module, block, reachable, may_return)? {
            continue;
        }
        match &block.terminator {
            Terminator::Return { .. }
            | Terminator::ReturnUnit { .. }
            | Terminator::ReturnStructural { .. } => return Ok(true),
            _ => {
                for (_, successor) in block.terminator.successor_edges() {
                    if let Some(next) = block_index(body, successor) {
                        stack.push(next);
                    }
                }
            }
        }
    }
    Ok(false)
}

/// Split each block `i` into `in = 2*i` and `out = 2*i + 1`.
/// Add `in -> out` iff the block does not stop at a park before its terminator,
/// and `out -> succ_in` for every CFG successor. Any cycle in this graph is a
/// park-free intra-machine loop.
fn has_step_cut_cfg_cycle(
    module: &TerminalModule,
    body: &TerminalMachine,
    reachable: &[MachineId],
    may_return: &[bool],
) -> Result<bool, &'static str> {
    let n = body.blocks.len();
    let mut adj = vec![Vec::<usize>::new(); n * 2];
    for (i, block) in body.blocks.iter().enumerate() {
        let b_in = i * 2;
        let b_out = b_in + 1;
        if !block_stops_before_terminator(module, block, reachable, may_return)? {
            adj[b_in].push(b_out);
        }
        for (_, successor) in block.terminator.successor_edges() {
            if let Some(next) = block_index(body, successor) {
                adj[b_out].push(next * 2);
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
    reachable: &[MachineId],
    may_return: &[bool],
) -> Result<Vec<usize>, &'static str> {
    let Some(entry) = block_index(body, body.entry) else {
        return Ok(Vec::new());
    };
    let mut visited = vec![false; body.blocks.len()];
    let mut stack = vec![entry];
    let mut callees = Vec::<usize>::new();
    let push_callee = |callees: &mut Vec<usize>, callee: MachineId| {
        if let Ok(idx) = reachable.binary_search(&callee)
            && let Err(at) = callees.binary_search(&idx)
        {
            callees.insert(at, idx);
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
                        if park_protocol(module, boundary_id)?.is_some() {
                            stopped = true;
                            break;
                        }
                    }
                    TargetMachineCallable::Machine(callee) => {
                        push_callee(&mut callees, callee);
                        if !machine_may_return(reachable, may_return, callee) {
                            stopped = true;
                            break;
                        }
                    }
                }
            } else if let OperationKind::CallMachine { contract, .. } = op.kind {
                let targets = callable_targets(module, contract)?;
                let mut any_returns = false;
                for callee in targets {
                    push_callee(&mut callees, callee);
                    if machine_may_return(reachable, may_return, callee) {
                        any_returns = true;
                    }
                }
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
            push_callee(&mut callees, *callee);
        }
        for (_, successor) in block.terminator.successor_edges() {
            if let Some(next) = block_index(body, successor) {
                stack.push(next);
            }
        }
    }
    Ok(callees)
}

/// Detect whether any cycle in `call_edges` contains at least one machine whose
/// whole-machine termination is not guaranteed.
fn has_unranked_call_cycle(
    module: &TerminalModule,
    reachable: &[MachineId],
    call_edges: &[Vec<usize>],
) -> Result<bool, &'static str> {
    let mut unranked = Vec::with_capacity(reachable.len());
    for &id in reachable {
        let body = module
            .machine(id)
            .ok_or("prepared worker references an absent machine")?;
        unranked.push(body.contract.termination != Termination::Terminates);
    }
    let n = reachable.len();
    for start in 0..n {
        if !unranked[start] {
            continue;
        }
        let mut visited = vec![false; n];
        let mut stack = call_edges[start].clone();
        while let Some(node) = stack.pop() {
            if node == start {
                return Ok(true);
            }
            if visited[node] {
                continue;
            }
            visited[node] = true;
            stack.extend_from_slice(&call_edges[node]);
        }
    }
    Ok(false)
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
