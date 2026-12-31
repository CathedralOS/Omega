// Least-fixed-point reachability over direct synchronous calls in a checked
// `TerminalModule`, deciding whether normal return is possible or must pass
// through a required callee.

use super::{
    CompletionGraphError, NormalCompletionDisposition, completion_disposition,
    validate_control_graph,
};
use semantic_vocabulary::{BlockId, MachineId};
use terminal_psi::TerminalModule;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InvocationOnReturn {
    /// An invocation is reachable and every normal return passes through it.
    Required,
    /// There is an invocation, but another path can return before it.
    Bypassed,
    /// No direct path of synchronous calls enters the required machine.
    Unreached,
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct BeforeInvocation {
    enters: bool,  // Some finite direct-call path reaches the required callee.
    returns: bool, // Some finite direct-call path returns normally without entering the required callee.
}

/// Read an exact checked Psi module. Unknown dispatch can return without
/// entering the requested machine. It earns no credit for a selected call.
/// Crashes, process exits and infinite executions produce no normal return.
pub fn invocation_on_return(
    module: &TerminalModule,
    root: MachineId,
    required: MachineId,
) -> Result<InvocationOnReturn, CompletionGraphError> {
    let answer = summarize_direct_paths(module, root, Some(required))?;
    Ok(if !answer.enters {
        InvocationOnReturn::Unreached
    } else if answer.returns {
        InvocationOnReturn::Bypassed
    } else {
        InvocationOnReturn::Required
    })
}

/// Whether the published body has a finite normal return path when ordinary
/// direct calls are followed into their callees. Opaque calls may return.
/// Use this for execution evidence on checked Psi. Callers still owe the
/// normal-continuation obligations of their callee's declared contract.
pub fn normal_return_possible_through_direct_calls(
    module: &TerminalModule,
    root: MachineId,
) -> Result<bool, CompletionGraphError> {
    Ok(summarize_direct_paths(module, root, None)?.returns)
}

fn summarize_direct_paths(
    module: &TerminalModule,
    root: MachineId,
    required: Option<MachineId>,
) -> Result<BeforeInvocation, CompletionGraphError> {
    // Keep execution state indexed by catalog position. Decoded modules may
    // use sparse identities; their numeric magnitude never controls allocation.
    let mut machines: Vec<_> = module.machines.iter().collect();
    if machines.len() > 1 && !machines.windows(2).all(|pair| pair[0].id < pair[1].id) {
        if !machines.is_sorted_by_key(|machine| machine.id) {
            machines.sort_unstable_by_key(|machine| machine.id);
        }
        if let Some(pair) = machines.windows(2).find(|pair| pair[0].id == pair[1].id) {
            return Err(CompletionGraphError::AmbiguousMachine(pair[0].id));
        }
    }
    let position = |id| {
        machines
            .binary_search_by_key(&id, |machine| machine.id)
            .map_err(|_| CompletionGraphError::UnknownMachine(id))
    };
    let root = position(root)?;
    let required = required.map(position).transpose()?;
    if let Some(required) = required {
        let target = machines[required];
        validate_control_graph(target).map_err(|error| CompletionGraphError::InvalidControl {
            machine: target.id,
            error,
        })?;
    }

    // Index the direct call closure, stopping at the required invocation.
    // Reverse caller edges live in a flat intrusive `u32` list (`caller_head`,
    // `caller_nodes`), and all reachable bodies share a single flat CSR arena.
    const NO_NODE: u32 = u32::MAX;
    let mut caller_head = vec![NO_NODE; machines.len()];
    let mut caller_nodes: Vec<(u32, u32)> = Vec::new();
    let mut summaries = vec![BeforeInvocation::default(); machines.len()];
    let mut bodies: Vec<Option<DirectBodySpan>> = vec![None; machines.len()];
    let mut arena = DirectBodiesArena::default();
    let mut reached = vec![false; machines.len()];
    let mut pending: Vec<u32> = vec![root as u32];
    while let Some(index_u32) = pending.pop() {
        let index = index_u32 as usize;
        if std::mem::replace(&mut reached[index], true) {
            continue;
        }
        let machine = machines[index];
        let body =
            crate::module_analyses::body_cursor::MachineBodyRef::from_machine_in(module, machine);
        let is_required = Some(index) == required;
        if is_required || body.is_empty() {
            summaries[index] = BeforeInvocation {
                enters: is_required,
                returns: !is_required,
            };
            continue;
        }
        super::validate_control_graph_body(machine, body).map_err(|error| {
            CompletionGraphError::InvalidControl {
                machine: machine.id,
                error,
            }
        })?;
        let mut blocks: Vec<(BlockId, usize)> = (0..body.len())
            .map(|slot| (body.block_id(slot), slot))
            .collect();
        if blocks.len() > 1 && !blocks.is_sorted_by_key(|&(id, _)| id) {
            blocks.sort_unstable_by_key(|&(id, _)| id);
        }
        let block_position = |id: BlockId| {
            blocks
                .binary_search_by_key(&id, |&(block_id, _)| block_id)
                .expect("the control graph was validated") as u32
        };
        let block_start = arena.blocks.len() as u32;
        let entry = block_position(machine.entry);
        arena.blocks.reserve(blocks.len());
        for &(_, block_slot) in &blocks {
            let call_start = arena.calls.len() as u32;
            let mut record_call = |callee| -> Result<(), CompletionGraphError> {
                let callee = position(callee)?;
                arena.calls.push(callee as u32);
                let head = caller_head[callee];
                if head == NO_NODE || caller_nodes[head as usize].0 != index_u32 {
                    caller_head[callee] = caller_nodes.len() as u32;
                    caller_nodes.push((index_u32, head));
                    pending.push(callee as u32);
                }
                Ok(())
            };
            for op_index in 0..body.block_op_count(block_slot) {
                if let Some((_, row)) = body.slab_op_row(block_slot, op_index)
                    && !matches!(
                        row.op_tag(),
                        Some(
                            terminal_psi::machines::body_slab::OpTag::Call
                                | terminal_psi::machines::body_slab::OpTag::CallUnit
                                | terminal_psi::machines::body_slab::OpTag::CallStructuralScalar
                                | terminal_psi::machines::body_slab::OpTag::CallStructural
                                | terminal_psi::machines::body_slab::OpTag::CallStructuralWithScalarArguments
                        )
                    )
                {
                    continue;
                }
                if let Some(callee) = body.op_at(block_slot, op_index).kind.direct_callee() {
                    record_call(callee)?;
                }
            }
            let succ_start = arena.successors.len() as u32;
            let mut returns = false;
            match completion_disposition(&body.terminator_at(block_slot)) {
                NormalCompletionDisposition::Return => returns = true,
                NormalCompletionDisposition::Stop => {}
                NormalCompletionDisposition::Invoke(callee) => record_call(callee)?,
                NormalCompletionDisposition::Successors(targets) => {
                    arena
                        .successors
                        .extend(targets.into_iter().map(block_position));
                }
            }
            let call_end = arena.calls.len() as u32;
            let succ_end = arena.successors.len() as u32;
            arena.blocks.push(DirectBlockSpan {
                call_start,
                call_end,
                succ_start,
                succ_end,
                returns,
            });
        }
        let block_end = arena.blocks.len() as u32;
        bodies[index] = Some(DirectBodySpan {
            entry,
            block_start,
            block_end,
        });
    }

    // Both facts describe finite paths. Start with no such paths and grow
    // them through recursive calls until no caller learns another outcome.
    let mut queued: Vec<_> = bodies.iter().map(Option::is_some).collect();
    let mut pending: Vec<u32> = (0..machines.len())
        .filter(|&index| queued[index])
        .map(|index| index as u32)
        .collect();
    let mut visited_scratch = Vec::new();
    let mut block_pending_scratch: Vec<u32> = Vec::new();
    while let Some(index_u32) = pending.pop() {
        let index = index_u32 as usize;
        queued[index] = false;
        let body = bodies[index].expect("only a checked body has direct calls");
        let answer = arena.before_invocation(
            body,
            &summaries,
            &mut visited_scratch,
            &mut block_pending_scratch,
        );
        if summaries[index] != answer {
            summaries[index] = answer;
            let mut node = caller_head[index];
            while node != NO_NODE {
                let (caller_u32, next) = caller_nodes[node as usize];
                let caller = caller_u32 as usize;
                if !std::mem::replace(&mut queued[caller], true) {
                    pending.push(caller_u32);
                }
                node = next;
            }
        }
    }
    Ok(summaries[root])
}

#[derive(Clone, Copy)]
struct DirectBodySpan {
    entry: u32,       // Block offset relative to `block_start`.
    block_start: u32, // Inclusive start in `DirectBodiesArena::blocks`.
    block_end: u32,   // Exclusive end in `DirectBodiesArena::blocks`.
}

#[derive(Clone, Copy)]
struct DirectBlockSpan {
    call_start: u32, // Inclusive start in `DirectBodiesArena::calls`.
    call_end: u32,   // Exclusive end in `DirectBodiesArena::calls`.
    succ_start: u32, // Inclusive start in `DirectBodiesArena::successors`.
    succ_end: u32,   // Exclusive end in `DirectBodiesArena::successors`.
    returns: bool,   // Block terminator can return normally to its caller.
}

#[derive(Default)]
struct DirectBodiesArena {
    calls: Vec<u32>,      // Catalog-sorted machine indices of direct callees.
    successors: Vec<u32>, // Local block indices relative to each body's `block_start`.
    blocks: Vec<DirectBlockSpan>,
}

impl DirectBodiesArena {
    fn before_invocation(
        &self,
        body: DirectBodySpan,
        summaries: &[BeforeInvocation],
        visited: &mut Vec<bool>,
        pending: &mut Vec<u32>,
    ) -> BeforeInvocation {
        let blocks = &self.blocks[body.block_start as usize..body.block_end as usize];
        let mut answer = BeforeInvocation::default();
        visited.clear();
        visited.resize(blocks.len(), false);
        pending.clear();
        pending.push(body.entry);
        'blocks: while let Some(index_u32) = pending.pop() {
            let index = index_u32 as usize;
            if std::mem::replace(&mut visited[index], true) {
                continue;
            }
            let block = blocks[index];
            for &callee in &self.calls[block.call_start as usize..block.call_end as usize] {
                let callee = summaries[callee as usize];
                answer.enters |= callee.enters;
                if !callee.returns {
                    continue 'blocks;
                }
            }
            answer.returns |= block.returns;
            pending.extend_from_slice(
                &self.successors[block.succ_start as usize..block.succ_end as usize],
            );
        }
        answer
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{ContractId, EdgeId, OperationId, ScalarType, ValueId};
    use terminal_psi::{
        Block, MachineContract, Operation, OperationKind, OperationResult, SuccessorEdge,
        TerminalMachine, Terminator, ValueDeclaration,
    };

    fn machine(id: MachineId, blocks: Vec<Block>) -> TerminalMachine {
        let mut contract = MachineContract::empty(ContractId::new(id.get()).unwrap());
        contract.parameters = blocks[0].parameters.to_vec();
        contract.parameter_order =
            vec![terminal_psi::BoundaryParameterKind::Scalar; contract.parameters.len()];
        TerminalMachine {
            call_formations: vec![].into(),
            assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            id,
            attachment: None,
            ranked_scc: None,
            structural_places: vec![].into(),
            block_entry_claims: vec![].into(),
            loan_completions: vec![].into(),
            content_identity_reshuffles: vec![].into(),
            content_partition_compositions: vec![].into(),
            entry: blocks[0].id,
            blocks: blocks.into(),
            contract,
        }
    }

    fn returning(block: u64, callees: &[MachineId]) -> Block {
        let mut body = Block::plain(
            BlockId::new(block).unwrap(),
            vec![],
            Terminator::ReturnUnit {
                edge: EdgeId::new(block).unwrap(),
                cleanup_actions: vec![].into(),
            },
        );
        for (index, &callee) in callees.iter().enumerate() {
            body.operations.push(Operation::unsuspended(
                OperationId::new(block + index as u64).unwrap(),
                OperationResult::Unit,
                OperationKind::CallUnit {
                    callee,
                    arguments: vec![].into(),
                    erased_arguments: vec![].into(),
                    erased_proof_arguments: vec![].into(),
                    structural_arguments: vec![].into(),
                    claim_transfers: vec![].into(),
                    requirement_obligations: vec![].into(),
                    crash_continuations: vec![].into(),
                },
            ));
        }
        body
    }

    fn split() -> Block {
        let successor = |edge, target| SuccessorEdge {
            edge: EdgeId::new(edge).unwrap(),
            target: BlockId::new(target).unwrap(),
            arguments: vec![].into(),
            erased_arguments: vec![].into(),
            erased_proof_arguments: vec![].into(),
            structural_arguments: vec![].into(),
            cleanup_actions: vec![].into(),
        };
        let condition = ValueDeclaration {
            id: ValueId::new(1).unwrap(),
            scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            qualifications: Default::default(),
            secrecy: Default::default(),
        };
        Block::plain(
            BlockId::new(1).unwrap(),
            vec![condition],
            Terminator::Conditional {
                condition: condition.id,
                when_true: successor(4, 2).into(),
                when_false: successor(5, 3).into(),
            },
        )
    }

    #[test]
    fn process_exit_in_an_ordinary_callee_excludes_entry_return() {
        let root = MachineId::new(1).unwrap();
        let helper = MachineId::new(2).unwrap();
        let mut module = TerminalModule::declarations();
        let mut exit = returning(2, &[]);
        exit.terminator = Terminator::ExternalCompletion {
            edge: EdgeId::new(2).unwrap(),
            boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
            kind: semantic_vocabulary::ExternalCompletionKind::ProcessExit,
            arguments: vec![].into(),
            structural_arguments: vec![].into(),
            requirement_obligations: vec![].into(),
            frontier_lower_bound: vec![].into(),
        };
        module.machines = vec![
            machine(root, vec![returning(1, &[helper])]),
            machine(helper, vec![returning(1, &[helper])]),
        ];
        assert_eq!(
            super::super::normal_completion_possible(&module, root),
            Ok(true)
        );
        assert_eq!(
            normal_return_possible_through_direct_calls(&module, root),
            Ok(false)
        );

        module.machines[1] = machine(helper, vec![split(), exit, returning(3, &[helper])]);
        assert_eq!(
            normal_return_possible_through_direct_calls(&module, root),
            Ok(false)
        );

        module.machines[1].blocks[2] = returning(3, &[]);
        assert_eq!(
            normal_return_possible_through_direct_calls(&module, root),
            Ok(true)
        );

        module.machines[1].blocks.clear();
        assert_eq!(
            normal_return_possible_through_direct_calls(&module, root),
            Ok(true)
        );
    }

    #[test]
    fn forwarding_reaches_the_exact_callee_and_a_returning_bypass_is_reported() {
        let (root, helper, required, sibling) = (
            MachineId::new(1).unwrap(),
            MachineId::new(2).unwrap(),
            MachineId::new(3).unwrap(),
            MachineId::new(4).unwrap(),
        );
        let mut module = TerminalModule::declarations();
        module.machines = vec![
            machine(root, vec![returning(1, &[helper])]),
            machine(helper, vec![returning(1, &[required])]),
            machine(required, vec![returning(1, &[])]),
            machine(sibling, vec![returning(1, &[])]),
        ];
        assert_eq!(
            invocation_on_return(&module, root, required),
            Ok(InvocationOnReturn::Required)
        );
        assert_eq!(
            invocation_on_return(&module, root, sibling),
            Ok(InvocationOnReturn::Unreached)
        );
        module.machines[0] = machine(
            root,
            vec![split(), returning(2, &[helper]), returning(3, &[sibling])],
        );
        assert_eq!(
            invocation_on_return(&module, root, required),
            Ok(InvocationOnReturn::Bypassed)
        );
        module.machines[0].blocks[2] = returning(3, &[required]);
        assert_eq!(
            invocation_on_return(&module, root, required),
            Ok(InvocationOnReturn::Required)
        );
        // A crash or an external completion cannot return to the caller.
        module.machines[0].blocks[2] = returning(3, &[]);
        for terminator in [
            Terminator::Crash {
                edge: EdgeId::new(3).unwrap(),
                cause: semantic_vocabulary::CrashCause::Trap,
                site_guard: vec![],
                frontier_lower_bound: vec![],
            },
            Terminator::ExternalCompletion {
                edge: EdgeId::new(3).unwrap(),
                boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                kind: semantic_vocabulary::ExternalCompletionKind::ProcessExit,
                arguments: vec![].into(),
                structural_arguments: vec![].into(),
                requirement_obligations: vec![].into(),
                frontier_lower_bound: vec![].into(),
            },
        ] {
            module.machines[0].blocks[2].terminator = terminator;
            assert_eq!(
                invocation_on_return(&module, root, required),
                Ok(InvocationOnReturn::Required)
            );
        }
        // This call site exists textually, but unbounded recursion never reaches it.
        module.machines[0] = machine(root, vec![returning(1, &[helper])]);
        module.machines[1].blocks = vec![returning(1, &[helper, required])].into();
        assert_eq!(
            invocation_on_return(&module, root, required),
            Ok(InvocationOnReturn::Unreached)
        );
    }

    #[test]
    fn direct_call_chain_past_64_machines_tracks_required_and_bypass() {
        let count = 72u64;
        let mut module = TerminalModule::declarations();
        for index in 1..count {
            let id = MachineId::new(index).unwrap();
            let next = MachineId::new(index + 1).unwrap();
            module
                .machines
                .push(machine(id, vec![returning(1, &[next])]));
        }
        let target = MachineId::new(count).unwrap();
        module
            .machines
            .push(machine(target, vec![returning(1, &[])]));
        let root = MachineId::new(1).unwrap();
        assert_eq!(
            invocation_on_return(&module, root, target),
            Ok(InvocationOnReturn::Required)
        );
        // Add a returning bypass halfway through the 72-machine chain.
        let mid = 35usize;
        let next_mid = MachineId::new((mid + 2) as u64).unwrap();
        module.machines[mid] = machine(
            MachineId::new((mid + 1) as u64).unwrap(),
            vec![split(), returning(2, &[next_mid]), returning(3, &[])],
        );
        assert_eq!(
            invocation_on_return(&module, root, target),
            Ok(InvocationOnReturn::Bypassed)
        );
    }
}
