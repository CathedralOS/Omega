//! A call owes its caller two separate promises: its possible waits fit the
//! caller's contract, and the source acknowledges each one. Markers
//! describe a call; they never turn a synchronous operation into a pause.
//!
//! The check reads canonical calls, not side-table claims. A source tail
//! call keeps its interface on the jump that reuses its frame. Inferred
//! contracts are the least fixed point of those same call envelopes.

use semantic_vocabulary::{
    CallableContractId, ContractId, InvocationSite, MachineId, TargetMachineCallable,
};
use terminal_check_tables::edges::Callee;
use terminal_check_tables::{Checked, Construct, RefusalReason};
use terminal_psi::{CallAcknowledgement, CallOrigin, CallSite, TerminalMachine, Terminator};

use crate::{Elaboration, refusal};

#[derive(Clone, Copy)]
struct Call {
    site: CallSite,
    callee: Callee,
    contract: Option<CallableContractId>,
    required_contract: Option<ContractId>,
    acknowledgement: CallAcknowledgement,
    tail: bool,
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
            .all(|(i, b)| b.id.get() == (i as u64) + 1)
        {
            return Self::Dense;
        }
        let mut entries: Vec<_> = blocks.iter().enumerate().map(|(i, b)| (b.id, i)).collect();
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
            Self::Linear => blocks.iter().position(|b| b.id == id),
            Self::Dense => {
                let slot = usize::try_from(id.get()).ok()?.checked_sub(1)?;
                (slot < blocks.len()).then_some(slot)
            }
            Self::Sorted(entries) => {
                let pos = entries.partition_point(|&(bid, _)| bid < id);
                entries
                    .get(pos)
                    .filter(|&&(bid, _)| bid == id)
                    .map(|&(_, idx)| idx)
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
    let mut reachable = vec![false; blocks.len()];
    let mut stack = vec![entry_idx];
    reachable[entry_idx] = true;
    while let Some(idx) = stack.pop() {
        let block = &blocks[idx];
        match &block.terminator {
            Terminator::Return { .. }
            | Terminator::ReturnUnit { .. }
            | Terminator::ReturnStructural { .. } => return true,
            Terminator::Jump { target, .. } => {
                if let Some(next) = block_index.get(blocks, *target)
                    && !reachable[next]
                {
                    reachable[next] = true;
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
                        && !reachable[next]
                    {
                        reachable[next] = true;
                        stack.push(next);
                    }
                }
            }
            Terminator::StructuralCase { cases, .. } => {
                for case in cases {
                    if let Some(next) = block_index.get(blocks, case.target)
                        && !reachable[next]
                    {
                        reachable[next] = true;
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
            .map_or(0u8, |idx| {
                let m = call_must(&calls[idx]);
                u8::from(m[0]) | (u8::from(m[1]) << 1)
            })
    };
    // Precompute per-block body and terminator-edge 2-bit must-effect masks once
    // rather than repeating `calls.binary_search_by_key` on every fixpoint round.
    let mut body_gen = vec![0u8; block_count];
    let mut total_gen = vec![0u8; block_count];
    for (idx, block) in blocks.iter().enumerate() {
        let mut mask = 0u8;
        for operation in &block.operations {
            mask |= call_mask(CallSite::Operation(operation.id));
            if mask == 3u8 {
                break;
            }
        }
        body_gen[idx] = mask;
        if mask != 3u8
            && let Some(edge) = match &block.terminator {
                Terminator::Jump { edge, .. } | Terminator::InvokeNoNormal { edge, .. } => {
                    Some(*edge)
                }
                _ => None,
            }
        {
            mask |= call_mask(CallSite::Edge(edge));
        }
        total_gen[idx] = mask;
    }

    let mut in_must = vec![UNREACHED; block_count];
    in_must[entry_idx] = 0u8;

    loop {
        let mut changed = false;
        for (idx, block) in blocks.iter().enumerate() {
            let entry_mask = in_must[idx];
            if entry_mask == UNREACHED {
                continue;
            }
            let cur = entry_mask | total_gen[idx];
            let mut visit_successor = |target| {
                if let Some(target_idx) = block_index.get(blocks, target) {
                    let prev = in_must[target_idx];
                    if prev == UNREACHED {
                        in_must[target_idx] = cur;
                        changed = true;
                    } else {
                        let next = prev & cur;
                        if next != prev {
                            in_must[target_idx] = next;
                            changed = true;
                        }
                    }
                }
            };
            match &block.terminator {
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
        if !changed {
            break;
        }
    }

    let mut saw_return = false;
    let mut ret_must = 3u8;
    for (idx, block) in blocks.iter().enumerate() {
        let entry_mask = in_must[idx];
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
            ret_must &= entry_mask | body_gen[idx];
        }
    }
    if saw_return {
        [(ret_must & 1u8) != 0, (ret_must & 2u8) != 0]
    } else {
        [false, false]
    }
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
    let mut machines = module
        .machines
        .iter()
        .map(|machine| calls(elaboration, machine).map(|calls| (machine, calls)))
        .collect::<Checked<Vec<_>>>()?;
    machines.sort_unstable_by_key(|(machine, _)| machine.id);
    let index = |id| {
        machines
            .binary_search_by_key(&id, |(machine, _)| machine.id)
            .ok()
    };
    // Explicit bounds are fixed interfaces, including conservative `true`.
    // Omitted private clauses begin at false and grow through checked calls.
    let mut inferred: Vec<_> = machines
        .iter()
        .map(|(machine, _)| declared(machine).map(|bound| bound.unwrap_or(false)))
        .collect();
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
    let envelope = |call: &Call, summaries: &[[bool; 2]], caller, site| -> Checked<[bool; 2]> {
        if let (Callee::Declared(TargetMachineCallable::Machine(body)), Some(required)) =
            (call.callee, call.required_contract)
        {
            module
                .invocation_machine_contract(body, Some(required))
                .ok_or_else(|| {
                    fault(
                        caller,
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
                        caller,
                        site,
                        "selected public contract has no complete operational envelope",
                    )
                })?;
            return Ok([envelope.suspends, envelope.blocks]);
        }
        match call.callee {
            Callee::Declared(TargetMachineCallable::Machine(id)) => index(id)
                .map(|position| summaries[position])
                .ok_or_else(|| fault(caller, site, "operational callee is unavailable")),
            Callee::Declared(TargetMachineCallable::Boundary(id)) => {
                crate::boundary_envelope_or_generated(module, id)
                    .map(|envelope| [envelope.suspends, envelope.blocks])
                    .ok_or_else(|| {
                        fault(
                            caller,
                            site,
                            "boundary has no complete operational contract",
                        )
                    })
            }
            Callee::Selected { callable } => {
                let contract = call.contract.ok_or_else(|| {
                    fault(
                        caller,
                        site,
                        "selected call has no complete operational contract",
                    )
                })?;
                let possibilities = resolve_selected(caller, callable, contract, site)?;
                let mut flags = [false; 2];
                for descriptor_id in &possibilities.descriptors {
                    let descriptor = module
                        .execution
                        .callables
                        .descriptor(*descriptor_id)
                        .ok_or_else(|| {
                            fault(caller, site, "invoked value names no exact descriptor")
                        })?;
                    let position = index(descriptor.machine).ok_or_else(|| {
                        fault(caller, site, "invoked descriptor machine is unavailable")
                    })?;
                    flags[0] |= summaries[position][0];
                    flags[1] |= summaries[position][1];
                }
                for input in &possibilities.inputs {
                    let env = &module
                        .execution
                        .callables
                        .contract(input.contract)
                        .ok_or_else(|| {
                            fault(
                                caller,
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
                                caller,
                                site,
                                "selected call has no complete operational contract",
                            )
                        })?
                        .envelope;
                    flags[0] |= env.suspends;
                    flags[1] |= env.blocks;
                }
                Ok(flags)
            }
        }
    };
    loop {
        let mut changed = false;
        for (position, (machine, calls)) in machines.iter().enumerate() {
            let mut contributes = [false; 2];
            for call in calls {
                let flags = envelope(call, &inferred, machine.id, at(call.site))?;
                for axis in 0..2 {
                    contributes[axis] |= flags[axis];
                }
            }
            let expected =
                std::array::from_fn(|axis| declared(machine)[axis].unwrap_or(contributes[axis]));
            if inferred[position] != expected {
                inferred[position] = expected;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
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
    loop {
        let mut changed = false;
        for (position, (machine, calls)) in machines.iter().enumerate() {
            let derived = compute_machine_must(machine, calls, |call| {
                call_must_flags(call, &must_summaries)
            });
            if must_summaries[position] != derived {
                must_summaries[position] = derived;
                changed = true;
            }
        }
        if !changed {
            break;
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
        for call in calls {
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
            let flags = envelope(call, &inferred, machine.id, site)?;
            let must_flags = call_must_flags(call, &must_summaries);
            let ack = call.acknowledgement;
            if ack.origin == CallOrigin::Authored
                && ack.acknowledges_suspend
                && !ack.suspension_position
            {
                return Err(violation(
                    "a suspend-marked call is nested outside a legal suspension position",
                ));
            }
            let ack_modalities = [
                ack.effective_suspend_modality(),
                ack.effective_block_modality(),
            ];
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
    let mut stated = 0usize;
    for machine in &module.machines {
        let mut frontiers = None;
        for operation in machine.operations() {
            let site = Construct::Operation(operation.id);
            let owed = expected.contains(&(machine.id, operation.id));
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
