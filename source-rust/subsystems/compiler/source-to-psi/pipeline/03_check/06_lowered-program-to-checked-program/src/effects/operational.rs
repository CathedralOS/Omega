// Checks operational effect ceilings (may/must suspend and block, must crash),
// call acknowledgements, and suspension crossing rosters against lowered calls.

use semantic_vocabulary::{
    CallableContractId, ContractId, InvocationSite, MachineId, TargetMachineCallable,
};
use terminal_check_tables::edges::Callee;
use terminal_check_tables::{Checked, Construct, RefusalReason};
use terminal_psi::{CallAcknowledgement, CallOrigin, CallSite, TerminalMachine, Terminator};

use crate::storage::places::InlineBitset;
use crate::{Elaboration, refusal};

#[derive(Clone, Copy)]
struct Call {
    site: CallSite,
    callee: Callee,
    contract: Option<CallableContractId>,
    required_contract: Option<ContractId>,
    acknowledgement: CallAcknowledgement,
    tail: bool, // True only for frame-reusing tail-call jumps whose target lives on the formation row.
}

fn at(site: CallSite) -> Construct {
    match site {
        CallSite::Operation(id) => Construct::Operation(id),
        CallSite::Edge(id) => Construct::Edge(id),
    }
}

fn fault(machine: MachineId, site: Construct, detail: &str) -> terminal_check_tables::Refusal {
    refusal(RefusalReason::ForeignIdentity, machine, site, detail)
}

fn published(machine: &TerminalMachine) -> [bool; 2] {
    [machine.published_may_suspend, machine.published_may_block]
}

fn inferred_flag_hint(machine: &TerminalMachine, axis: usize) -> bool {
    published(machine)[axis]
}

// Three-tier lookup for `BlockId -> slice index`: small CFGs scan linearly to
// avoid allocating, dense 1-based IDs index directly, and sparse IDs binary-search.
enum BlockIndex {
    Linear,
    Dense,
    Sorted(Vec<(semantic_vocabulary::BlockId, usize)>),
}

impl BlockIndex {
    fn new(blocks: &[terminal_psi::Block]) -> Self {
        if blocks.len() <= 8 {
            return Self::Linear;
        }
        if blocks
            .iter()
            .enumerate()
            .all(|(index, block)| block.id.get() == (index as u64) + 1)
        {
            return Self::Dense;
        }
        let mut entries: Vec<_> = blocks
            .iter()
            .enumerate()
            .map(|(index, block)| (block.id, index))
            .collect();
        // Stable sort preserves first-match semantics of `Iterator::position`.
        entries.sort_by_key(|&(id, _)| id);
        Self::Sorted(entries)
    }

    #[inline]
    fn get(
        &self,
        blocks: &[terminal_psi::Block],
        id: semantic_vocabulary::BlockId,
    ) -> Option<usize> {
        match self {
            Self::Linear => blocks.iter().position(|block| block.id == id),
            Self::Dense => {
                let slot = usize::try_from(id.get()).ok()?.checked_sub(1)?;
                (slot < blocks.len()).then_some(slot)
            }
            Self::Sorted(entries) => {
                let position = entries.partition_point(|&(bid, _)| bid < id);
                entries
                    .get(position)
                    .filter(|&&(bid, _)| bid == id)
                    .map(|&(_, block_index)| block_index)
            }
        }
    }
}

fn has_reachable_normal_return(machine: &TerminalMachine) -> bool {
    let blocks = &machine.blocks;
    let block_index = BlockIndex::new(blocks);
    let Some(entry_idx) = block_index.get(blocks, machine.entry) else {
        return false;
    };
    if matches!(
        blocks[entry_idx].terminator,
        Terminator::Return { .. }
            | Terminator::ReturnUnit { .. }
            | Terminator::ReturnStructural { .. }
    ) {
        return true;
    }
    let mut reachable = InlineBitset::new();
    let mut stack = vec![entry_idx];
    reachable.insert(entry_idx);
    while let Some(block_slot) = stack.pop() {
        let block = &blocks[block_slot];
        match &block.terminator {
            Terminator::Return { .. }
            | Terminator::ReturnUnit { .. }
            | Terminator::ReturnStructural { .. } => return true,
            Terminator::Jump { target, .. } => {
                if let Some(next) = block_index.get(blocks, *target)
                    && reachable.insert(next)
                {
                    stack.push(next);
                }
            }
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                for target in [when_true.target, when_false.target] {
                    if let Some(next) = block_index.get(blocks, target)
                        && reachable.insert(next)
                    {
                        stack.push(next);
                    }
                }
            }
            Terminator::StructuralCase { cases, .. } => {
                for case in cases {
                    if let Some(next) = block_index.get(blocks, case.target)
                        && reachable.insert(next)
                    {
                        stack.push(next);
                    }
                }
            }
            Terminator::Crash { .. }
            | Terminator::PrivilegeExit { .. }
            | Terminator::EliminateEmpty { .. }
            | Terminator::InvokeNoNormal { .. }
            | Terminator::ExternalCompletion { .. } => {}
        }
    }
    false
}

fn compute_machine_must(
    machine: &TerminalMachine,
    calls: &[Call],
    call_must: impl Fn(&Call) -> [bool; 2],
) -> [bool; 2] {
    // 2-bit mask per block: bit 0 = must-suspend, bit 1 = must-block;
    // `UNREACHED` marks unvisited blocks so the first predecessor initializes
    // the mask instead of intersecting with zero.
    const UNREACHED: u8 = u8::MAX;
    if calls.is_empty()
        || !calls.iter().any(|call| {
            let must = call_must(call);
            must[0] || must[1]
        })
    {
        return [false, false];
    }
    let blocks = &machine.blocks;
    let block_count = blocks.len();
    let block_index = BlockIndex::new(blocks);
    let Some(entry_idx) = block_index.get(blocks, machine.entry) else {
        return [false, false];
    };
    let call_mask = |site: CallSite| -> u8 {
        calls
            .binary_search_by_key(&site, |call| call.site)
            .ok()
            .map_or(0u8, |call_index| {
                let must_effects = call_must(&calls[call_index]);
                u8::from(must_effects[0]) | (u8::from(must_effects[1]) << 1)
            })
    };
    // Precompute per-block body and terminator-edge 2-bit must-effect masks once
    // rather than repeating `calls.binary_search_by_key` on every fixpoint round.
    let mut body_gen = vec![0u8; block_count];
    let mut total_gen = vec![0u8; block_count];
    for (block_index, block) in blocks.iter().enumerate() {
        let mut mask = 0u8;
        for operation in &block.operations {
            mask |= call_mask(CallSite::Operation(operation.id));
            if mask == 3u8 {
                break;
            }
        }
        body_gen[block_index] = mask;
        if mask != 3u8
            && let Some(edge) = match &block.terminator {
                Terminator::Jump { edge, .. } | Terminator::InvokeNoNormal { edge, .. } => {
                    Some(*edge)
                }
                Terminator::EliminateEmpty { .. }
                | Terminator::ExternalCompletion { .. }
                | Terminator::Conditional { .. }
                | Terminator::StructuralCase { .. }
                | Terminator::Return { .. }
                | Terminator::ReturnUnit { .. }
                | Terminator::ReturnStructural { .. }
                | Terminator::Crash { .. }
                | Terminator::PrivilegeExit { .. } => None,
            }
        {
            mask |= call_mask(CallSite::Edge(edge));
        }
        total_gen[block_index] = mask;
    }

    let mut in_must = vec![UNREACHED; block_count];
    let mut in_worklist = InlineBitset::new();
    let mut worklist = Vec::with_capacity(block_count);
    in_must[entry_idx] = 0u8;
    in_worklist.insert(entry_idx);
    worklist.push(entry_idx);

    while let Some(block_position) = worklist.pop() {
        in_worklist.remove(block_position);
        let entry_mask = in_must[block_position];
        let exit_mask = entry_mask | total_gen[block_position];
        let mut visit_successor = |target| {
            if let Some(target_idx) = block_index.get(blocks, target) {
                let prev = in_must[target_idx];
                let updated = if prev == UNREACHED {
                    in_must[target_idx] = exit_mask;
                    true
                } else {
                    let next = prev & exit_mask;
                    if next != prev {
                        in_must[target_idx] = next;
                        true
                    } else {
                        false
                    }
                };
                if updated && in_worklist.insert(target_idx) {
                    worklist.push(target_idx);
                }
            }
        };
        match &blocks[block_position].terminator {
            Terminator::Jump { target, .. } => visit_successor(*target),
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                visit_successor(when_true.target);
                visit_successor(when_false.target);
            }
            Terminator::StructuralCase { cases, .. } => {
                for case in cases {
                    visit_successor(case.target);
                }
            }
            Terminator::Return { .. }
            | Terminator::ReturnUnit { .. }
            | Terminator::ReturnStructural { .. }
            | Terminator::Crash { .. }
            | Terminator::PrivilegeExit { .. }
            | Terminator::EliminateEmpty { .. }
            | Terminator::InvokeNoNormal { .. }
            | Terminator::ExternalCompletion { .. } => {}
        }
    }

    let mut saw_return = false;
    let mut ret_must = 3u8;
    for (block_index, block) in blocks.iter().enumerate() {
        let entry_mask = in_must[block_index];
        if entry_mask == UNREACHED {
            continue;
        }
        if matches!(
            block.terminator,
            Terminator::Return { .. }
                | Terminator::ReturnUnit { .. }
                | Terminator::ReturnStructural { .. }
        ) {
            saw_return = true;
            ret_must &= entry_mask | body_gen[block_index];
        }
    }
    if saw_return {
        [(ret_must & 1u8) != 0, (ret_must & 2u8) != 0]
    } else {
        [false, false]
    }
}

struct CallEnvelopeRecord {
    fixed_flags: [bool; 2], // [may_suspend, may_block] from fixed contracts, boundaries, or selected ceilings.
    callee_start: usize, // Start offset into `call_callee_positions` for machine callees solved by fixpoint.
    callee_end: usize,   // Exclusive end offset into `call_callee_positions`.
}

fn build_reverse_caller_csr(
    machine_count: usize,
    reverse_edges: &mut Vec<(usize, usize)>,
) -> (Vec<usize>, Vec<usize>) {
    reverse_edges.sort_unstable();
    reverse_edges.dedup();
    let mut offsets = vec![0usize; machine_count + 1];
    for &(callee_position, _) in reverse_edges.iter() {
        offsets[callee_position + 1] += 1;
    }
    for machine_position in 0..machine_count {
        offsets[machine_position + 1] += offsets[machine_position];
    }
    let callers = reverse_edges
        .iter()
        .map(|&(_, caller_position)| caller_position)
        .collect();
    (offsets, callers)
}

// Least fixed point over reverse caller edges: axes pinned by an explicit
// declared ceiling (`Some(_)`) stay fixed and block upward propagation; `None`
// axes inherit `true` from any reachable callee.
fn propagate_inferred_operational_worklist(
    declared_flags: &[[Option<bool>; 2]],
    base_flags: &[[bool; 2]],
    reverse_offsets: &[usize],
    reverse_callers: &[usize],
) -> Vec<[bool; 2]> {
    let machine_count = declared_flags.len();
    let mut inferred = Vec::with_capacity(machine_count);
    let mut in_worklist = InlineBitset::new();
    let mut worklist = Vec::with_capacity(machine_count);
    for machine_position in 0..machine_count {
        let initial = [
            declared_flags[machine_position][0].unwrap_or(base_flags[machine_position][0]),
            declared_flags[machine_position][1].unwrap_or(base_flags[machine_position][1]),
        ];
        inferred.push(initial);
        if initial[0] || initial[1] {
            in_worklist.insert(machine_position);
            worklist.push(machine_position);
        }
    }
    while let Some(callee_position) = worklist.pop() {
        in_worklist.remove(callee_position);
        let callee_flags = inferred[callee_position];
        let start = reverse_offsets[callee_position];
        let end = reverse_offsets[callee_position + 1];
        for &caller_position in &reverse_callers[start..end] {
            let mut updated = false;
            for axis in 0..2 {
                if callee_flags[axis]
                    && declared_flags[caller_position][axis].is_none()
                    && !inferred[caller_position][axis]
                {
                    inferred[caller_position][axis] = true;
                    updated = true;
                }
            }
            if updated && in_worklist.insert(caller_position) {
                worklist.push(caller_position);
            }
        }
    }
    inferred
}

fn declared(machine: &TerminalMachine) -> [Option<bool>; 2] {
    terminal_semantics::calls::operational_dependencies::fixed_ceilings(
        &machine.contract,
        machine.closed_reach_application.as_ref(),
    )
}

fn calls(elaboration: &Elaboration, machine: &TerminalMachine) -> Checked<Vec<Call>> {
    let malformed = |detail| fault(machine.id, Construct::Machine, detail);
    if machine
        .call_formations
        .windows(2)
        .any(|pair| pair[0].site >= pair[1].site)
    {
        return Err(malformed(
            "call acknowledgements are not strictly ordered by site",
        ));
    }
    let formation = |site| {
        machine
            .call_formations
            .binary_search_by_key(&site, |row| row.site)
            .ok()
            .map(|position| &machine.call_formations[position])
    };
    let tables = elaboration
        .tables
        .machines
        .get(machine.id)
        .ok_or_else(|| malformed("operational caller has no invocation tables"))?;
    let sites = crate::call_contracts::MachineCalls::new(machine, tables)?;
    let invocation = |site| -> Checked<_> {
        let (id, inputs) = sites
            .get(site)
            .ok_or_else(|| malformed("operational call has no unique exact invocation row"))?;
        let row = tables.invocations.get(id).expect("indexed invocation row");
        crate::call_contracts::invocation_with_inputs(
            &elaboration.module,
            machine,
            tables,
            id,
            row,
            inputs,
        )
    };
    let tails = crate::call_contracts::TailCallSites::new(machine);
    let mut calls = Vec::new();
    for block in &machine.blocks {
        for operation in &block.operations {
            let site = InvocationSite::Operation(operation.id);
            if crate::call_contracts::operation_inputs(operation).is_some() {
                let actual = invocation(site)?;
                calls.push(Call {
                    site: CallSite::Operation(operation.id),
                    callee: actual.inputs.callee,
                    contract: actual.inputs.contract,
                    required_contract: actual.inputs.required_contract,
                    acknowledgement: CallAcknowledgement::default(),
                    tail: false,
                });
            }
        }
        if let Some(site) = crate::call_contracts::terminator_site(&block.terminator) {
            let actual = invocation(site)?;
            calls.push(Call {
                site: CallSite::Edge(block.terminator.edge()),
                callee: actual.inputs.callee,
                contract: actual.inputs.contract,
                required_contract: actual.inputs.required_contract,
                acknowledgement: CallAcknowledgement::default(),
                tail: false,
            });
        } else if let Terminator::Jump { edge, .. } = &block.terminator
            && let Some(row) = formation(CallSite::Edge(*edge))
            && let Some(callee) = row.tail_callee
        {
            let tail = crate::call_contracts::tail_call(
                &elaboration.module,
                &elaboration.nominal_calls,
                &tails,
                callee,
                *edge,
            )?;
            calls.push(Call {
                site: row.site,
                callee: Callee::Declared(tail.callee.id.into()),
                contract: None,
                required_contract: None,
                acknowledgement: CallAcknowledgement::default(),
                tail: true,
            });
        }
    }
    calls.sort_unstable_by_key(|call| call.site);
    for row in &machine.call_formations {
        let position = calls
            .binary_search_by_key(&row.site, |call| call.site)
            .map_err(|_| malformed("call acknowledgement names no canonical call"))?;
        let call = &mut calls[position];
        if row
            .tail_callee
            .is_some_and(|callee| call.callee != Callee::Declared(callee.into()))
            || (row.tail_callee.is_some() && !matches!(row.site, CallSite::Edge(_)))
        {
            return Err(malformed(
                "tail call acknowledgement names a different callable",
            ));
        }
        // A real invocation carries its target in the operation/terminator;
        // only a frame-reusing jump may repeat it in the formation row.
        if row.tail_callee.is_some() != call.tail {
            return Err(malformed("ordinary invocation has a tail-call interface"));
        }
        call.acknowledgement = row.acknowledgement;
    }
    Ok(calls)
}

pub(crate) fn judge(elaboration: &Elaboration) -> Checked<()> {
    let module = &elaboration.module;
    let extract = |machine| calls(elaboration, machine).map(|calls| (machine, calls));
    let mut machines = if worker_budget::current_workers() > 1 && module.machines.len() >= 64 {
        use worker_budget::prelude::*;
        // Indexed collection preserves module order even for competing refusals.
        module
            .machines
            .par_iter()
            .map(extract)
            .collect::<Checked<Vec<_>>>()?
    } else {
        module
            .machines
            .iter()
            .map(extract)
            .collect::<Checked<Vec<_>>>()?
    };
    machines.sort_unstable_by_key(|(machine, _)| machine.id);
    let index = |id| {
        machines
            .binary_search_by_key(&id, |(machine, _)| machine.id)
            .ok()
    };
    let has_selected = machines.iter().any(|(_, calls)| {
        calls
            .iter()
            .any(|call| matches!(call.callee, Callee::Selected { .. }))
    });
    let callable_values = if has_selected {
        let first = machines
            .first()
            .map(|(machine, _)| machine.id)
            .expect("selected call belongs to a machine");
        Some(
            terminal_semantics::callable_values::terminal_callable_values(module)
                .map_err(|reason| fault(first, Construct::Machine, &reason))?,
        )
    } else {
        None
    };
    let resolve_selected = |caller, callable, contract, site| {
        let values = callable_values.as_ref().ok_or_else(|| {
            fault(
                caller,
                site,
                "callable origins were not prepared for operational checking",
            )
        })?;
        let possibilities = terminal_semantics::callable_values::resolve_callable_value(
            values,
            terminal_semantics::callable_values::CallableValueQuery::Scalar {
                machine: caller,
                value: callable,
                contract,
            },
        )
        .map_err(|reason| fault(caller, site, reason))?;
        if possibilities.descriptors.is_empty()
            && possibilities.inputs.is_empty()
            && possibilities.unresolved_ceilings.is_empty()
        {
            return Err(fault(
                caller,
                site,
                "invoked callable has no value origin or explicit ceiling",
            ));
        }
        Ok(possibilities)
    };
    let machine_count = machines.len();
    let mut declared_flags = Vec::with_capacity(machine_count);
    let mut base_flags = vec![[false; 2]; machine_count];
    let mut call_records: Vec<CallEnvelopeRecord> = Vec::new();
    let mut machine_call_ranges: Vec<(usize, usize)> = Vec::with_capacity(machine_count);
    let mut call_callee_positions: Vec<usize> = Vec::new();
    let mut inferred_reverse_edges: Vec<(usize, usize)> = Vec::new();
    let mut direct_reverse_edges: Vec<(usize, usize)> = Vec::new();

    for (position, (machine, calls)) in machines.iter().enumerate() {
        declared_flags.push(declared(machine));
        let record_start = call_records.len();
        for call in calls {
            let site = at(call.site);
            if let Callee::Declared(TargetMachineCallable::Machine(id)) = call.callee
                && let Some(callee_position) = index(id)
            {
                direct_reverse_edges.push((callee_position, position));
            }
            let callee_start = call_callee_positions.len();
            let fixed_flags =
                if let (Callee::Declared(TargetMachineCallable::Machine(body)), Some(required)) =
                    (call.callee, call.required_contract)
                {
                    module
                        .invocation_machine_contract(body, Some(required))
                        .ok_or_else(|| {
                            fault(
                                machine.id,
                                site,
                                "selected call has no matching public operational contract",
                            )
                        })?;
                    let envelope = module
                        .execution
                        .callables
                        .declaration_envelope(required)
                        .ok_or_else(|| {
                            fault(
                                machine.id,
                                site,
                                "selected public contract has no complete operational envelope",
                            )
                        })?;
                    [envelope.suspends, envelope.blocks]
                } else {
                    match call.callee {
                        Callee::Declared(TargetMachineCallable::Machine(id)) => {
                            let callee_position = index(id).ok_or_else(|| {
                                fault(machine.id, site, "operational callee is unavailable")
                            })?;
                            call_callee_positions.push(callee_position);
                            inferred_reverse_edges.push((callee_position, position));
                            [false, false]
                        }
                        Callee::Declared(TargetMachineCallable::Boundary(id)) => {
                            crate::boundary_envelope_or_generated(module, id)
                                .map(|envelope| [envelope.suspends, envelope.blocks])
                                .ok_or_else(|| {
                                    fault(
                                        machine.id,
                                        site,
                                        "boundary has no complete operational contract",
                                    )
                                })?
                        }
                        Callee::Selected { callable } => {
                            let contract = call.contract.ok_or_else(|| {
                                fault(
                                    machine.id,
                                    site,
                                    "selected call has no complete operational contract",
                                )
                            })?;
                            let possibilities =
                                resolve_selected(machine.id, callable, contract, site)?;
                            let mut flags = [false; 2];
                            for descriptor_id in &possibilities.descriptors {
                                let descriptor = module
                                    .execution
                                    .callables
                                    .descriptor(*descriptor_id)
                                    .ok_or_else(|| {
                                        fault(
                                            machine.id,
                                            site,
                                            "invoked value names no exact descriptor",
                                        )
                                    })?;
                                let callee_position =
                                    index(descriptor.machine).ok_or_else(|| {
                                        fault(
                                            machine.id,
                                            site,
                                            "invoked descriptor machine is unavailable",
                                        )
                                    })?;
                                call_callee_positions.push(callee_position);
                                inferred_reverse_edges.push((callee_position, position));
                            }
                            for input in &possibilities.inputs {
                                let env = &module
                                    .execution
                                    .callables
                                    .contract(input.contract)
                                    .ok_or_else(|| {
                                        fault(
                                            machine.id,
                                            site,
                                            "selected call has no complete operational contract",
                                        )
                                    })?
                                    .envelope;
                                flags[0] |= env.suspends;
                                flags[1] |= env.blocks;
                            }
                            for ceiling in &possibilities.unresolved_ceilings {
                                let env = &module
                                    .execution
                                    .callables
                                    .contract(*ceiling)
                                    .ok_or_else(|| {
                                        fault(
                                            machine.id,
                                            site,
                                            "selected call has no complete operational contract",
                                        )
                                    })?
                                    .envelope;
                                flags[0] |= env.suspends;
                                flags[1] |= env.blocks;
                            }
                            flags
                        }
                    }
                };
            let callee_end = call_callee_positions.len();
            base_flags[position][0] |= fixed_flags[0];
            base_flags[position][1] |= fixed_flags[1];
            call_records.push(CallEnvelopeRecord {
                fixed_flags,
                callee_start,
                callee_end,
            });
        }
        machine_call_ranges.push((record_start, call_records.len()));
    }

    let (inferred_rev_offsets, inferred_rev_callers) =
        build_reverse_caller_csr(machine_count, &mut inferred_reverse_edges);
    let inferred = propagate_inferred_operational_worklist(
        &declared_flags,
        &base_flags,
        &inferred_rev_offsets,
        &inferred_rev_callers,
    );

    // Greatest fixed point for must-suspend / must-block on every normal return path.
    let mut must_summaries: Vec<[bool; 2]> = machines
        .iter()
        .map(|(machine, _)| {
            [
                machine.contract.declared_must_suspend || inferred_flag_hint(machine, 0),
                machine.contract.declared_must_block || inferred_flag_hint(machine, 1),
            ]
        })
        .collect();
    let call_must_flags = |call: &Call, must_summaries: &[[bool; 2]]| -> [bool; 2] {
        match call.callee {
            Callee::Declared(TargetMachineCallable::Machine(id)) => {
                index(id).map_or([false, false], |position| must_summaries[position])
            }
            Callee::Declared(TargetMachineCallable::Boundary(_)) | Callee::Selected { .. } => {
                [false, false]
            }
        }
    };
    let (direct_rev_offsets, direct_rev_callers) =
        build_reverse_caller_csr(machine_count, &mut direct_reverse_edges);
    let mut must_in_worklist = InlineBitset::new();
    let mut must_worklist = Vec::with_capacity(machine_count);
    for (position, (machine, calls)) in machines.iter().enumerate() {
        let derived = compute_machine_must(machine, calls, |call| {
            call_must_flags(call, &must_summaries)
        });
        if must_summaries[position] != derived {
            must_summaries[position] = derived;
            let start = direct_rev_offsets[position];
            let end = direct_rev_offsets[position + 1];
            for &caller_position in &direct_rev_callers[start..end] {
                if must_in_worklist.insert(caller_position) {
                    must_worklist.push(caller_position);
                }
            }
        }
    }
    while let Some(position) = must_worklist.pop() {
        must_in_worklist.remove(position);
        let (machine, calls) = &machines[position];
        let derived = compute_machine_must(machine, calls, |call| {
            call_must_flags(call, &must_summaries)
        });
        if must_summaries[position] != derived {
            must_summaries[position] = derived;
            let start = direct_rev_offsets[position];
            let end = direct_rev_offsets[position + 1];
            for &caller_position in &direct_rev_callers[start..end] {
                if must_in_worklist.insert(caller_position) {
                    must_worklist.push(caller_position);
                }
            }
        }
    }

    let mut suspension = None;
    let mut crossings = Vec::new();
    for (position, (machine, calls)) in machines.iter().enumerate() {
        if published(machine) != inferred[position] {
            return Err(fault(
                machine.id,
                Construct::Machine,
                "internal compiler error: exported operational contract differs from its declared or inferred signature",
            ));
        }
        if machine.contract.declared_must_suspend && !must_summaries[position][0] {
            return Err(refusal(
                RefusalReason::Violation,
                machine.id,
                Construct::Machine,
                "machine declares guaranteed `suspends` without suspending on every normal path",
            ));
        }
        if machine.contract.declared_must_block && !must_summaries[position][1] {
            return Err(refusal(
                RefusalReason::Violation,
                machine.id,
                Construct::Machine,
                "machine declares guaranteed `blocks` without blocking on every normal path",
            ));
        }
        if machine.contract.declared_must_crash && has_reachable_normal_return(machine) {
            return Err(refusal(
                RefusalReason::Violation,
                machine.id,
                Construct::Machine,
                "machine declares guaranteed `crashes` without eliminating every normal return path",
            ));
        }
        if machine.declaration.as_ref().is_some_and(|declaration| {
            [
                declaration.published_may_suspend,
                declaration.published_may_block,
            ] != published(machine)
        }) {
            return Err(fault(
                machine.id,
                Construct::Machine,
                "callable declaration and body disagree on their operational contract",
            ));
        }
        let (record_start, record_end) = machine_call_ranges[position];
        for (call, record) in calls.iter().zip(&call_records[record_start..record_end]) {
            let site = at(call.site);
            let refuse_call = |reason, detail| {
                let span = elaboration.sources.get(machine.id).and_then(|sources| {
                    sources
                        .call_targets
                        .iter()
                        .find(|(at, _)| *at == call.site)
                        .map(|(_, span)| *span)
                        .or_else(|| match call.site {
                            CallSite::Operation(id) => sources.operations.get(id)?.authored_span(),
                            CallSite::Edge(id) => sources.edges.get(id)?.authored_span(),
                        })
                });
                refusal(reason, machine.id, site, detail).with_source_span(span)
            };
            let violation = |detail| refuse_call(RefusalReason::Violation, detail);
            let mut flags = record.fixed_flags;
            for &callee_position in &call_callee_positions[record.callee_start..record.callee_end] {
                flags[0] |= inferred[callee_position][0];
                flags[1] |= inferred[callee_position][1];
            }
            let must_flags = call_must_flags(call, &must_summaries);
            let ack = call.acknowledgement;
            if ack.origin == CallOrigin::Authored
                && ack.suspend_modality.is_possible()
                && !ack.suspension_position
            {
                return Err(violation(
                    "a suspend-marked call is nested outside a legal suspension position",
                ));
            }
            let ack_modalities = [ack.suspend_modality, ack.block_modality];
            for axis in 0..2 {
                if ack.origin == CallOrigin::Authored
                    && ack_modalities[axis].is_guaranteed()
                    && !must_flags[axis]
                {
                    return Err(violation(if axis == 0 {
                        "bare `suspends` acknowledgement requires a guaranteed-suspending callee; omit it or write `suspends?`"
                    } else {
                        "bare `blocks` acknowledgement requires a guaranteed-blocking callee; omit it or write `blocks?`"
                    }));
                }
                if !flags[axis] {
                    continue;
                }
                if !published(machine)[axis] {
                    let (ceiling, detail) = if axis == 0 {
                        (
                            crate::ceilings::Axis::Suspension,
                            "call may suspend but its caller's suspends ceiling is false",
                        )
                    } else {
                        (
                            crate::ceilings::Axis::Blocking,
                            "call may block but its caller's blocks ceiling is false",
                        )
                    };
                    return Err(refuse_call(RefusalReason::ExceededCeiling(ceiling), detail));
                }
                if !ack_modalities[axis].is_possible() {
                    return Err(violation(if axis == 0 {
                        "call may suspend and requires a `suspends?` or `suspends` acknowledgement"
                    } else {
                        "call may block and requires a `blocks?` or `blocks` acknowledgement"
                    }));
                }
            }
            if flags[0] {
                match call.site {
                    CallSite::Operation(operation) if !call.tail => {
                        crossings.push((machine.id, operation));
                    }
                    // A folded intra-machine loop jump transfers control within the
                    // same activation frame; any actual suspension occurs at a
                    // checked call operation in the target block, not at the jump.
                    CallSite::Edge(_) if call.tail => {}
                    // A crossing is a property of an operation. A non-returning
                    // terminator call (`InvokeNoNormal`) has none.
                    CallSite::Operation(_) | CallSite::Edge(_) => {
                        suspension.get_or_insert((machine.id, site));
                    }
                }
            }
        }
    }
    if let Some((machine, site)) = suspension {
        return Err(refusal(
            RefusalReason::Unsupported,
            machine,
            site,
            "a possibly suspending terminal call needs a checked suspension crossing",
        ));
    }
    crossings_are_stated(elaboration, &crossings)
}

/// Every call operation that may suspend, and no other operation, carries a
/// suspension crossing, and the module states for each exactly the site and
/// plan this checker reconstructs from the operations themselves.
/// calls_and_outcomes.md, "Suspension": "Completeness requires an
/// independently established possibly-suspending crossing roster. Matching a
/// producer's site and plan is not enough: deleting both must not erase a
/// required crossing."
///
/// What a live value owes to cross (`wiki/spec/resources/suspension.md`):
/// Omega has no separate carry-policy data property for suspension. A live
/// resource claim is refused before it could cross here
/// (`activation_storage::validate_module`). An open ownership or invariant
/// window is checked by `plain_affine` / `borrowed_storage`, and a loan is not
/// ended by the call, so the loan judgment already holds every lender for as
/// long as its borrower is live.
fn crossings_are_stated(
    elaboration: &Elaboration,
    expected: &[(
        semantic_vocabulary::MachineId,
        semantic_vocabulary::OperationId,
    )],
) -> Checked<()> {
    use terminal_semantics::suspension_frontier::{MachineFrontiers, call_site};
    let module = &elaboration.module;
    let mut sorted_expected = expected.to_vec();
    sorted_expected.sort_unstable();
    let mut stated = 0usize;
    for machine in &module.machines {
        let mut frontiers = None;
        for operation in machine.operations() {
            let site = Construct::Operation(operation.id);
            let owed = sorted_expected
                .binary_search(&(machine.id, operation.id))
                .is_ok();
            let Some(crossing) = operation.suspension_crossing else {
                if owed {
                    return Err(fault(
                        machine.id,
                        site,
                        "a possibly suspending call carries no suspension crossing",
                    ));
                }
                continue;
            };
            if !owed {
                return Err(fault(
                    machine.id,
                    site,
                    "a suspension crossing is on an operation that cannot suspend",
                ));
            }
            stated += 1;
            let plan = frontiers
                .get_or_insert_with(|| MachineFrontiers::new(module, machine))
                .call_plan(operation.id, crossing)
                .map_err(|reason| fault(machine.id, site, reason))?;
            let mut plans = module
                .execution
                .suspension_call_plans
                .iter()
                .filter(|plan| plan.crossing == crossing);
            if plans.next() != Some(&plan) || plans.next().is_some() {
                return Err(fault(
                    machine.id,
                    site,
                    "a suspension plan is not the live frontier of its call",
                ));
            }
            let mut sites = module
                .execution
                .suspension_call_sites
                .iter()
                .filter(|site| site.crossing == crossing);
            if sites.next() != Some(&call_site(module, &plan)) || sites.next().is_some() {
                return Err(fault(
                    machine.id,
                    site,
                    "a suspension site does not commit to the live frontier of its call",
                ));
            }
        }
    }
    if stated != module.execution.suspension_call_plans.len()
        || stated != module.execution.suspension_call_sites.len()
        || u32::try_from(stated).ok() != Some(module.execution.suspension_call_plan_count)
    {
        return Err(fault(
            semantic_vocabulary::MachineId::new(1).expect("nonzero diagnostic identity"),
            Construct::Machine,
            "the module states a suspension site or plan no call owns",
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{build_reverse_caller_csr, propagate_inferred_operational_worklist};

    #[test]
    fn parallel_calls_preserve_verdict_and_first_refusal() {
        use std::fmt::Write;
        let mut source = String::from("machine step0(value: u64) -> u64 { value }\n");
        for index in 1..70 {
            writeln!(
                source,
                "machine step{index}(value: u64) -> u64 {{ step{}(value) }}",
                index - 1
            )
            .unwrap();
        }
        source.push_str("machine entry(value: u64) -> u64 { step69(value) }");
        let mut lowered = crate::test_pipeline::lower_entry_with_core(&source);
        let run = |workers, input: &crate::Elaboration| {
            worker_budget::ExecutionBudget::with_workers(workers)
                .unwrap()
                .run(|| super::judge(input))
        };
        assert!(lowered.module.machines.len() >= 64);
        assert_eq!(run(1, &lowered), Ok(()));
        assert_eq!(run(16, &lowered), Ok(()));
        for slot in [5, 61] {
            let machine = &mut lowered.module.machines[slot];
            let row = terminal_psi::CallFormation {
                site: terminal_psi::CallSite::Edge(semantic_vocabulary::EdgeId::new(1).unwrap()),
                acknowledgement: Default::default(),
                tail_callee: None,
            };
            machine.call_formations = vec![row, row].into();
        }
        let first = run(1, &lowered).unwrap_err();
        assert_eq!(
            first.site,
            terminal_check_tables::RefusalSite::Machine(
                lowered.module.machines[5].id,
                super::Construct::Machine
            )
        );
        assert_eq!(run(16, &lowered), Err(first));
    }

    #[test]
    fn inferred_operational_worklist_propagates_chains_cycles_and_respects_declared_ceilings() {
        // Call graph:
        //   0 -> 1 -> 2 -> 3 (suspends via boundary)
        //   1 <-> 4 (cycle, blocks via 4's boundary)
        //   5 -> 1 (declared suspends = Some(false), blocks = None)
        //   6 -> 5 (inherits blocks from 5, does NOT inherit suspends because 5 declares Some(false))
        let declared_flags = [
            [None, None],
            [None, None],
            [None, None],
            [None, None],
            [None, None],
            [Some(false), None],
            [None, None],
        ];
        let base_flags = [
            [false, false],
            [false, false],
            [false, false],
            [true, false],
            [false, true],
            [false, false],
            [false, false],
        ];
        let mut reverse_edges = vec![
            (1, 0),
            (2, 1),
            (3, 2),
            (4, 1),
            (1, 4),
            (1, 5),
            (5, 6),
            // Duplicate edge to test dedup
            (2, 1),
        ];
        let (offsets, callers) = build_reverse_caller_csr(declared_flags.len(), &mut reverse_edges);
        let inferred = propagate_inferred_operational_worklist(
            &declared_flags,
            &base_flags,
            &offsets,
            &callers,
        );
        assert_eq!(
            inferred,
            vec![
                [true, true],
                [true, true],
                [true, false],
                [true, false],
                [true, true],
                [false, true],
                [false, true],
            ]
        );
    }
}
