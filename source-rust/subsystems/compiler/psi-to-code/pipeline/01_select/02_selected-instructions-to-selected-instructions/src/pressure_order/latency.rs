// Support module for `pressure_order`: `schedule-research`-gated x86-64 list
// scheduler that reorders pure arithmetic windows (up to `WIDTH` rows) around
// 3-cycle multiplies, verified by an independent inversion check before
// applying the permutation in place.
use super::{
    Kind, OptimizationWorkBudget, RegisterOperandAccess, SelectedFunction, SelectedInstruction,
    renumber_function,
};
use std::cmp::Reverse;

const WIDTH: usize = 32;

pub(crate) struct Trial {
    distance: usize, // Max lookahead past the earliest pending row (`0` = original, `4` = near, `WIDTH` = height).
    machine: Option<u64>, // Optional single-machine filter from `OMEGA_RESEARCH_SCHEDULE_MACHINE`.
}

pub(crate) fn trial() -> Option<Trial> {
    let distance = match std::env::var("OMEGA_RESEARCH_SCHEDULE").ok()?.as_str() {
        "original" => 0,
        "near" => 4,
        "height" => WIDTH,
        _ => return None,
    };
    let machine = match std::env::var("OMEGA_RESEARCH_SCHEDULE_MACHINE") {
        Ok(value) => Some(value.parse().ok()?),
        Err(std::env::VarError::NotPresent) => None,
        Err(std::env::VarError::NotUnicode(_)) => return None,
    };
    Some(Trial { distance, machine })
}

fn latency(row: &SelectedInstruction) -> usize {
    if matches!(
        row.kind,
        Kind::WrappingMultiplyI64 | Kind::WrappingMultiplyI64Immediate { .. }
    ) {
        3
    } else {
        1
    }
}

fn pure(row: &SelectedInstruction) -> bool {
    let Some((output, inputs)) = row.operands.split_last() else {
        return false;
    };
    matches!(
        row.kind,
        Kind::WrappingAddI64
            | Kind::WrappingSubtractI64
            | Kind::WrappingMultiplyI64
            | Kind::WrappingMultiplyI64Immediate { .. }
            | Kind::BitwiseAndI64
            | Kind::BitwiseOrI64
            | Kind::BitwiseXorI64
    ) && row.implicit_uses.is_empty()
        && row.implicit_defs.is_empty()
        && row.provenance.edges.is_empty()
        && !row.provenance.has_any_obligations()
        && row.provenance.work_settles_only_claimed_sites()
        && output.access == RegisterOperandAccess::Def
        && inputs
            .iter()
            .all(|input| input.access == RegisterOperandAccess::Use)
        && row.operands.iter().all(|operand| {
            operand.fixed_view.is_none() && operand.tied_to.is_none() && !operand.early_clobber
        })
}

// True, anti and output dependencies. Every admitted row has one result.
fn conflict(first: &SelectedInstruction, second: &SelectedInstruction) -> bool {
    first.operands.iter().any(|left| {
        second.operands.iter().any(|right| {
            left.virtual_register == right.virtual_register
                && (left.access.writes() || right.access.writes())
        })
    })
}

// Every operation has empty implicit inputs and outputs. Preserve the last
// clobber of each unit even when intervening LEAs leave flags alone. Freeze
// at least one row at the boundary so the permutation always fits the mask.
fn prefix(rows: &[SelectedInstruction]) -> &[SelectedInstruction] {
    let mut earliest = rows.len().saturating_sub(1);
    let mut seen_inline = [register_model::RegisterUnitId(0); 16];
    let mut seen_inline_len = 0usize;
    let mut seen_overflow: Vec<register_model::RegisterUnitId> = Vec::new();
    for (position, row) in rows.iter().enumerate().rev() {
        for &unit in &row.clobbers {
            let already_seen =
                seen_inline[..seen_inline_len].contains(&unit) || seen_overflow.contains(&unit);
            if !already_seen {
                if seen_inline_len < seen_inline.len() {
                    seen_inline[seen_inline_len] = unit;
                    seen_inline_len += 1;
                } else {
                    seen_overflow.push(unit);
                }
                earliest = position;
            }
        }
    }
    &rows[..earliest]
}

#[derive(Clone, Copy, Debug)]
struct WindowOrder {
    slots: [u8; WIDTH], // Permutation of `0..len`: `slots[new_pos] = old_pos`.
    len: u8,            // Active prefix length (`<= WIDTH`).
}

impl WindowOrder {
    fn as_slice(&self) -> &[u8] {
        &self.slots[..usize::from(self.len)]
    }
}

impl std::ops::Deref for WindowOrder {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        self.as_slice()
    }
}

impl<const N: usize> PartialEq<[usize; N]> for WindowOrder {
    fn eq(&self, other: &[usize; N]) -> bool {
        self.as_slice().len() == N
            && self
                .as_slice()
                .iter()
                .zip(other)
                .all(|(&slot, &expected)| usize::from(slot) == expected)
    }
}

impl PartialEq for WindowOrder {
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl Eq for WindowOrder {}

fn plan(rows: &[SelectedInstruction], distance: usize) -> Option<WindowOrder> {
    if rows.len() < 4 || rows.len() > WIDTH || !rows.iter().any(|row| latency(row) > 1) {
        return None;
    }
    let mut predecessors = [0u32; WIDTH];
    let mut successors = [0u32; WIDTH];
    let mut heights = [0u8; WIDTH];
    for (position, row) in rows.iter().enumerate().rev() {
        let mut tail = 0u8;
        for successor in position + 1..rows.len() {
            if conflict(row, &rows[successor]) {
                predecessors[successor] |= 1 << position;
                successors[position] |= 1 << successor;
                tail = tail.max(heights[successor]);
            }
        }
        heights[position] = (latency(row) as u8).saturating_add(tail);
    }
    let mut pending = u32::MAX >> (WIDTH - rows.len());
    let mut ready = [0u16; WIDTH];
    let mut cycle = 0u16;
    let mut order = [0u8; WIDTH];
    let mut order_len = 0usize;
    while pending != 0 {
        let first = pending.trailing_zeros() as usize;
        let next = (first..rows.len().min(first + distance + 1))
            .filter(|&position| {
                pending & (1 << position) != 0 && predecessors[position] & pending == 0
            })
            .min_by_key(|&position| {
                (
                    ready[position].max(cycle),
                    Reverse(heights[position]),
                    position,
                )
            })?;
        cycle = cycle.max(ready[next]);
        pending &= !(1 << next);
        order[order_len] = next as u8;
        order_len += 1;
        let ready_at = cycle.saturating_add(latency(&rows[next]) as u16);
        let mut remaining = successors[next];
        while remaining != 0 {
            let successor = remaining.trailing_zeros() as usize;
            remaining &= remaining - 1;
            ready[successor] = ready[successor].max(ready_at);
        }
        cycle = cycle.saturating_add(1);
    }
    order[..order_len]
        .iter()
        .enumerate()
        .any(|(index, &slot)| usize::from(slot) != index)
        .then_some(WindowOrder {
            slots: order,
            len: order_len as u8,
        })
}

// Independently check each inversion by walking register uses and definitions.
// Keep the final flag clobber fixed outside the permutation.
fn valid(rows: &[SelectedInstruction], order: &[u8]) -> bool {
    if rows.len() != order.len() || rows.len() > WIDTH {
        return false;
    }
    let mut seen = 0u32;
    for &slot in order {
        let position = usize::from(slot);
        let Some(row) = rows.get(position) else {
            return false;
        };
        if seen & (1u32 << position) != 0 {
            return false;
        }
        let mut unseen = ((1u32 << position) - 1) & !seen;
        while unseen != 0 {
            let index = unseen.trailing_zeros() as usize;
            unseen &= unseen - 1;
            let earlier = &rows[index];
            if earlier.vreg_defs().any(|value| {
                row.vreg_uses()
                    .chain(row.vreg_defs())
                    .any(|other| other == value)
            }) || earlier
                .vreg_uses()
                .any(|value| row.vreg_defs().any(|other| other == value))
            {
                return false;
            }
        }
        seen |= 1u32 << position;
    }
    true
}

fn apply_permutation_in_place<T>(slice: &mut [T], order: &[u8]) {
    debug_assert_eq!(slice.len(), order.len());
    debug_assert!(order.len() <= WIDTH);
    let mut placed = 0u32;
    for start in 0..order.len() {
        if placed & (1u32 << start) != 0 {
            continue;
        }
        let mut destination = start;
        placed |= 1u32 << destination;
        loop {
            let source = usize::from(order[destination]);
            if source == start {
                break;
            }
            slice.swap(destination, source);
            destination = source;
            placed |= 1u32 << destination;
        }
    }
}

pub(crate) fn apply(
    functions: &mut [SelectedFunction],
    budget: OptimizationWorkBudget,
    trial: Trial,
) {
    let mut visits = budget.rule_evaluations().min(65_536);
    let mut checks = budget.validation_steps().min(65_536);
    let mut candidates = budget.candidates().min(256);
    let mut commits = budget.commits().min(64);
    let mut changes: Vec<(usize, WindowOrder)> = Vec::new();
    for function in functions {
        if commits == 0 || candidates == 0 || visits == 0 {
            break;
        }
        visits -= 1;
        if trial
            .machine
            .is_some_and(|machine| machine != function.machine.get())
        {
            continue;
        }
        if function.blocks.len() != 1
            || function.blocks[0].instructions.len() > 1024
            || !function.boundary_settlements.is_empty()
            || !function.ids_are_positions()
        {
            continue;
        }
        let rows = &function.blocks[0].instructions;
        if rows.len() as u64 > visits {
            break;
        }
        visits -= rows.len() as u64;
        let mut start = 0;
        changes.clear();
        while start < rows.len() && candidates > 0 {
            if !pure(&rows[start]) {
                start += 1;
                continue;
            }
            let mut end = start + 1;
            while end < rows.len() && end - start <= WIDTH && pure(&rows[end]) {
                end += 1;
            }
            let window = prefix(&rows[start..end]);
            if window.len() >= 4 && window.iter().any(|row| latency(row) > 1) {
                let work = (window.len() * window.len()) as u64;
                if work > visits || work > checks {
                    break;
                }
                visits -= work;
                candidates -= 1;
                if let Some(order) = plan(window, trial.distance) {
                    checks -= work;
                    if valid(window, &order) {
                        changes.push((start, order));
                    }
                }
            }
            start = end;
        }
        if !changes.is_empty() {
            worker_budget::record_event(
                function.machine.get(),
                format_args!("schedule arithmetic windows={}", changes.len()),
            );
            let instructions = &mut function.blocks[0].instructions;
            for &(start, order) in &changes {
                let order_slice = order.as_slice();
                apply_permutation_in_place(
                    &mut instructions[start..start + order_slice.len()],
                    order_slice,
                );
            }
            renumber_function(function);
            commits -= 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pressure_order::tests::example;
    use selected_instructions::VirtualRegisterId;
    use target::NativeTarget;

    fn arithmetic() -> Vec<SelectedInstruction> {
        let function = example(NativeTarget::linux_x64(), [0, 1, 2, 3]);
        let mut rows = vec![function.blocks[0].instructions[8].clone(); 5];
        for (index, row) in rows.iter_mut().enumerate() {
            row.kind = if index % 2 == 0 {
                Kind::WrappingMultiplyI64
            } else {
                Kind::WrappingAddI64
            };
            row.operands[0].virtual_register =
                VirtualRegisterId(if index % 2 == 0 { 0 } else { index as u32 + 1 });
            row.operands[1].virtual_register = VirtualRegisterId(1);
            row.operands[2].virtual_register = VirtualRegisterId(index as u32 + 2);
        }
        rows
    }

    #[test]
    fn issues_independent_products_during_multiply_latency() {
        let rows = arithmetic();
        assert!(rows.iter().all(pure));
        assert_eq!(plan(&rows, 0), None);
        let order = plan(&rows, 4).unwrap();
        assert_eq!(order, [0, 2, 4, 1, 3]);
        assert!(valid(&rows, &order));
        assert!(!valid(&rows, &[1, 0, 2, 3, 4]));
        assert!(!valid(&rows, &[0, 2, 2, 1, 3]));
        assert!(!valid(&rows, &[0, 1, 2, 3, 5]));
    }

    #[test]
    fn rejects_reversed_writes_and_early_overwrites() {
        let mut rows = arithmetic();
        for register in [0, 2] {
            rows[2].operands[2].virtual_register = VirtualRegisterId(register);
            assert!(conflict(&rows[0], &rows[2]));
            assert!(!valid(&rows, &[2, 0, 1, 3, 4]));
        }
        rows[0].operands[0].tied_to = Some(2);
        assert!(!pure(&rows[0]));
        rows[1].kind = Kind::CopyI64;
        assert!(!pure(&rows[1]));
    }

    #[test]
    fn preserves_the_last_writer_across_flag_neutral_adds() {
        let mut rows = arithmetic();
        let unit = register_model::RegisterUnitId(96);
        for row in &mut rows {
            row.clobbers.clear();
        }
        rows[0].clobbers.push(unit);
        rows[2].clobbers.push(unit);
        assert_eq!(prefix(&rows), &rows[..2]);
        rows[4].clobbers.push(register_model::RegisterUnitId(97));
        assert_eq!(prefix(&rows), &rows[..2]);
        rows[4].clobbers.push(unit);
        assert_eq!(prefix(&rows), &rows[..4]);
    }

    #[test]
    fn retains_last_clobber_and_honors_budget() {
        let mut function = example(NativeTarget::linux_x64(), [0, 1, 2, 3]);
        let mut rows = arithmetic();
        rows.push(rows[0].clone());
        for (position, row) in rows.iter_mut().enumerate() {
            row.id = selected_instructions::SelectedInstructionId(position as u32 + 5);
        }
        function.blocks[0].instructions.splice(5.., rows);
        let original = function.clone();
        let small = OptimizationWorkBudget::new(1, 1, 1, 1, 1).unwrap();
        apply(
            std::slice::from_mut(&mut function),
            small,
            Trial {
                distance: 4,
                machine: None,
            },
        );
        assert_eq!(function, original);
        let budget = OptimizationWorkBudget::new(4096, 8, 4096, 8, 1).unwrap();
        apply(
            std::slice::from_mut(&mut function),
            budget,
            Trial {
                distance: 4,
                machine: Some(0),
            },
        );
        assert_eq!(function, original);
        let machine = function.machine.get();
        apply(
            std::slice::from_mut(&mut function),
            budget,
            Trial {
                distance: 4,
                machine: Some(machine),
            },
        );
        assert_eq!(
            function.blocks[0].instructions[6].kind,
            Kind::WrappingMultiplyI64
        );
        assert_eq!(
            function.blocks[0].instructions[10],
            original.blocks[0].instructions[10]
        );
        assert!(function.ids_are_positions());
    }

    #[test]
    fn in_place_permutation_and_overflow_clobber_prefix_match_spec() {
        let mut items = vec![10, 20, 30, 40, 50, 60, 70, 80];
        let order = [0u8, 2, 4, 1, 3, 7, 5, 6];
        let expected: Vec<i32> = order
            .iter()
            .map(|&index| items[usize::from(index)])
            .collect();
        apply_permutation_in_place(&mut items, &order);
        assert_eq!(items, expected);

        let mut rows = arithmetic();
        for row in &mut rows {
            row.clobbers.clear();
        }
        for unit_id in 0u16..20 {
            rows[1]
                .clobbers
                .push(register_model::RegisterUnitId(unit_id));
            if unit_id != 18 {
                rows[4]
                    .clobbers
                    .push(register_model::RegisterUnitId(unit_id));
            }
        }
        assert_eq!(prefix(&rows), &rows[..1]);
        rows[4].clobbers.push(register_model::RegisterUnitId(18));
        assert_eq!(prefix(&rows), &rows[..4]);

        let mut inlined_row = rows[0].clone();
        assert!(pure(&inlined_row));
        inlined_row.provenance.push_inlined_obligation(
            semantic_vocabulary::MachineId::new(9).unwrap(),
            semantic_vocabulary::ObligationId::new(1).unwrap(),
        );
        assert!(
            !pure(&inlined_row),
            "instruction carrying inlined_obligations must not be admitted as pure in latency scheduling"
        );

        let mut settled = example(NativeTarget::linux_x64(), [0, 1, 2, 3]);
        let mut sched_rows = arithmetic();
        sched_rows.push(sched_rows[0].clone());
        for (position, row) in sched_rows.iter_mut().enumerate() {
            row.id = selected_instructions::SelectedInstructionId(position as u32 + 5);
        }
        settled.blocks[0].instructions.splice(5.., sched_rows);
        std::sync::Arc::make_mut(&mut settled.contracts)
            .boundary_settlements
            .push(selected_instructions::SelectedBoundarySettlement {
                block: settled.blocks[0].id,
                instruction_index: 6,
                settlement:
                    selected_instructions::SelectedBoundarySettlementPayload::HostedExitProcessI32 {
                        edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                        execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                            target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
                        ),
                        boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                        source: semantic_vocabulary::ValueId::new(1).unwrap(),
                    },
            });
        let settled_before = settled.clone();
        let budget = OptimizationWorkBudget::new(4096, 8, 4096, 8, 1).unwrap();
        apply(
            std::slice::from_mut(&mut settled),
            budget,
            Trial {
                distance: 4,
                machine: None,
            },
        );
        assert_eq!(
            settled, settled_before,
            "latency scheduler must skip functions with boundary_settlements"
        );
    }
}
