// Bounded x86 scalar scheduling. A register bit names a vreg and an issue
// bit names an instruction in the current window. No register merging.
use super::{
    Kind, RegisterOperandAccess, SelectedFunction, SelectedInstruction, VirtualRegisterId,
    renumber_function,
};
use selected_instructions::{
    compaction::{EdgeRegister, successor_registers},
    terminator_instruction, terminator_successors,
};
use std::cmp::Reverse;

const WIDTH: usize = 64;

fn bit(value: VirtualRegisterId) -> u128 {
    1u128 << value.0
}

fn before(row: &SelectedInstruction, after: u128) -> u128 {
    let live = row.vreg_defs().fold(after, |set, value| set & !bit(value));
    row.vreg_uses().fold(live, |set, value| set | bit(value))
}

// Edge arguments are read here. Parameters are defined on entry to the
// successor and must not propagate backwards through the back edge.
fn exits(function: &SelectedFunction, visits: &mut u64) -> Option<Vec<u128>> {
    let mut transfers = Vec::new();
    for block in &function.blocks {
        let mut used = 0;
        let mut killed = 0;
        let mut edges = Vec::new();
        for edge in terminator_successors(&block.terminator) {
            let mut parameters = 0;
            successor_registers(edge, |role, value| match role {
                EdgeRegister::Argument | EdgeRegister::Structural | EdgeRegister::Case => {
                    used |= bit(value)
                }
                EdgeRegister::Parameter | EdgeRegister::CaseParameter => parameters |= bit(value),
            });
            edges.push((edge.block.0 as usize, parameters));
        }
        let terminal = terminator_instruction(&block.terminator);
        let exit_uses = used;
        for row in std::iter::once(terminal).chain(block.instructions.iter().rev()) {
            used = before(row, used);
            for value in row.vreg_defs() {
                killed |= bit(value);
            }
        }
        transfers.push((used, killed, edges, exit_uses));
    }
    let mut incoming = vec![0; transfers.len()];
    let mut outgoing = incoming.clone();
    loop {
        let mut changed = false;
        for (index, (used, killed, edges, exit_uses)) in transfers.iter().enumerate().rev() {
            *visits = visits.checked_sub(1 + edges.len() as u64)?;
            let mut live = 0;
            for &(target, parameters) in edges {
                live |= incoming[target] & !parameters;
            }
            outgoing[index] = live | exit_uses;
            let entry = used | (live & !killed);
            changed |= incoming[index] != entry;
            incoming[index] = entry;
        }
        if !changed {
            return Some(outgoing);
        }
    }
}

fn load(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::Load64 { .. } | Kind::Load32 { .. } | Kind::Load16 { .. } | Kind::Load8 { .. }
    )
}

fn movable(row: &SelectedInstruction) -> bool {
    let Some((output, inputs)) = row.operands.split_last() else {
        return false;
    };
    (super::reduction(row)
        || load(row.kind)
        || matches!(
            row.kind,
            Kind::BitwiseXorI64Immediate { .. }
                | Kind::BitwiseOrI64Immediate { .. }
                | Kind::BitwiseAndI64Immediate { .. }
                | Kind::MaterializeI64 { .. }
                | Kind::CopyI64
                | Kind::WrappingMultiplyI64Immediate { .. }
                | Kind::WrappingAddI64Immediate { .. }
        ))
        && inputs.len() <= 2
        && output.access == RegisterOperandAccess::Def
        && inputs
            .iter()
            .all(|input| input.access == RegisterOperandAccess::Use)
        && row.operands.iter().all(|operand| {
            operand.fixed_view.is_none() && operand.tied_to.is_none() && !operand.early_clobber
        })
        && row.implicit_uses.is_empty()
        && row.implicit_defs.is_empty()
        && row.provenance.edges.is_empty()
        && !row.provenance.has_any_obligations()
        && row.provenance.work_settles_only_claimed_sites()
}

// A copy with a surviving source cannot share its home with the result.
// Count these pair costs before committing to the new interference graph.
fn cost<'a>(
    reverse: impl Iterator<Item = &'a SelectedInstruction>,
    mut live: u128,
) -> (u32, usize) {
    let mut peak = live.count_ones();
    let mut broken = 0;
    for row in reverse {
        if row.kind == Kind::CopyI64 && row.vreg_uses().any(|value| live & bit(value) != 0) {
            broken += 1;
        }
        live = before(row, live);
        peak = peak.max(live.count_ones());
    }
    (peak, broken)
}

// Sethi-Ullman order is a tie-breaker, since shared operands and ordered
// loads can invalidate a tree's optimal order. Visit each producer once.
fn demand_order(rows: &[SelectedInstruction]) -> [usize; WIDTH] {
    let mut producer = [None::<usize>; 128];
    let mut demand = [1u8; WIDTH];
    let mut inputs = [[None; 2]; WIDTH];
    let mut roots = u64::MAX >> (WIDTH - rows.len());
    for (index, row) in rows.iter().enumerate() {
        for (slot, value) in row.vreg_uses().enumerate() {
            if let Some(parent) = producer[value.0 as usize] {
                inputs[index][slot] = Some(parent);
                roots &= !(1u64 << parent);
            }
        }
        inputs[index].sort_by_key(|input| Reverse(input.map(|parent| demand[parent])));
        if let [Some(first), second] = inputs[index] {
            demand[index] = demand[first]
                + u8::from(
                    second.is_some_and(|other| other != first && demand[other] == demand[first]),
                );
        }
        producer[row.vreg_defs().next().unwrap().0 as usize] = Some(index);
    }
    let mut rank = [usize::MAX; WIDTH];
    let mut stack = Vec::new();
    let mut next = 0;
    while roots != 0 {
        let root = roots.trailing_zeros() as usize;
        roots &= roots - 1;
        stack.push((root, false));
        while let Some((index, expanded)) = stack.pop() {
            if rank[index] != usize::MAX {
                continue;
            }
            if expanded {
                rank[index] = next;
                next += 1;
            } else {
                stack.push((index, true));
                stack.extend(
                    inputs[index]
                        .iter()
                        .rev()
                        .flatten()
                        .map(|&parent| (parent, false)),
                );
            }
        }
    }
    rank
}

fn plan(rows: &[SelectedInstruction], live_out: u128, old: (u32, usize)) -> Option<Vec<usize>> {
    let mut required = [0u64; WIDTH];
    let rank = demand_order(rows);
    let mut readers = [0u64; 128];
    let mut seen = 0;
    let mut loads = 0;
    for (index, row) in rows.iter().enumerate() {
        for value in row.vreg_uses() {
            seen |= bit(value);
            readers[value.0 as usize] |= 1 << index;
        }
        let result = row.vreg_defs().next()?;
        // Reject anti/output dependencies and destructive updates.
        if seen & bit(result) != 0 {
            return None;
        }
        seen |= bit(result);
        if load(row.kind) {
            required[index] |= loads;
            loads |= 1 << index;
        }
    }
    // Preserve the final writer of every architectural unit. No observer
    // or implicit definition can occur inside this window.
    for (index, row) in rows.iter().enumerate().rev() {
        let result = row.vreg_defs().next()?;
        let users = readers[result.0 as usize];
        for (later, dependencies) in required
            .iter_mut()
            .enumerate()
            .take(rows.len())
            .skip(index + 1)
        {
            if users & (1 << later) != 0 {
                *dependencies |= 1 << index;
            }
        }
        for unit in &row.clobbers {
            if let Some(last) = rows.iter().rposition(|other| other.clobbers.contains(unit))
                && last != index
            {
                required[last] |= 1 << index;
            }
        }
    }
    let mut pending = u64::MAX >> (WIDTH - rows.len());
    let mut order = Vec::with_capacity(rows.len());
    while pending != 0 {
        let chosen = (0..rows.len())
            .filter(|&index| pending & (1 << index) != 0 && required[index] & pending == 0)
            .min_by_key(|&index| {
                let row = &rows[index];
                let mut killed = 0u128;
                for value in row.vreg_uses() {
                    if live_out & bit(value) == 0
                        && readers[value.0 as usize] & pending == 1 << index
                    {
                        killed |= bit(value);
                    }
                }
                let produced = row
                    .vreg_defs()
                    .any(|value| live_out & bit(value) != 0 || readers[value.0 as usize] != 0);
                let split_copy = row.kind == Kind::CopyI64 && killed == 0;
                (
                    i32::from(produced) - killed.count_ones() as i32,
                    split_copy,
                    rank[index],
                    index,
                )
            })?;
        order.push(chosen);
        pending &= !(1 << chosen);
    }
    let new = cost(order.iter().rev().map(|&index| &rows[index]), live_out);
    (new.0 < old.0 && new.1 <= old.1).then_some(order)
}

pub(super) fn schedule(
    function: &mut SelectedFunction,
    capacity: u16,
    visits: &mut u64,
    checks: &mut u64,
    candidates: &mut u64,
) -> bool {
    if capacity == 0 || !function.ids_are_positions() {
        return false;
    }
    let Some(outgoing) = exits(function, visits) else {
        return false;
    };
    let mut changed = false;
    for (block, mut live) in function.blocks.iter_mut().zip(outgoing) {
        live = before(terminator_instruction(&block.terminator), live);
        let rows = &mut block.instructions;
        let mut end = rows.len();
        while end > 0 && *candidates > 0 {
            let mut start = end;
            while start > 0 && end - start < WIDTH && movable(&rows[start - 1]) {
                start -= 1;
            }
            if start == end {
                end -= 1;
                live = before(&rows[end], live);
                continue;
            }
            let window = &mut rows[start..end];
            let work = window.len().pow(2) as u64;
            let old = cost(window.iter().rev(), live);
            if window.len() >= 3 && work <= *visits && work <= *checks && old.0 > capacity.into() {
                *visits -= work;
                *checks -= work;
                *candidates -= 1;
                if let Some(order) = plan(window, live, old) {
                    // Instruction IDs can contain gaps. Permute by position.
                    let mut originals: [usize; WIDTH] = std::array::from_fn(|index| index);
                    for (rank, original) in order.into_iter().enumerate() {
                        let source = rank
                            + originals[rank..window.len()]
                                .iter()
                                .position(|&entry| entry == original)
                                .unwrap();
                        originals.swap(rank, source);
                        window.swap(rank, source);
                    }
                    changed = true;
                }
            }
            live = window
                .iter()
                .rev()
                .fold(live, |after, row| before(row, after));
            end = start;
        }
    }
    if changed {
        renumber_function(function);
    }
    changed
}
