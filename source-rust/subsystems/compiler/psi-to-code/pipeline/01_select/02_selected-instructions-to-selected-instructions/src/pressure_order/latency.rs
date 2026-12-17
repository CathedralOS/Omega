//! Research-only x86-64 list scheduling before physical homes are assigned.
use super::{
    Kind, OptimizationWorkBudget, RegisterOperandAccess, SelectedFunction, SelectedInstruction,
    renumber_function,
};
use std::cmp::Reverse;

const WIDTH: usize = 32;

pub(crate) struct Trial {
    distance: usize,
    machine: Option<u64>,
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
        && row.provenance.obligations.is_empty()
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
    let limit = rows
        .iter()
        .enumerate()
        .position(|(position, row)| {
            row.clobbers.iter().any(|unit| {
                !rows[position + 1..]
                    .iter()
                    .any(|later| later.clobbers.contains(unit))
            })
        })
        .unwrap_or_else(|| rows.len().saturating_sub(1));
    &rows[..limit]
}

#[derive(Clone, Copy, Debug)]
struct WindowOrder {
    slots: [usize; WIDTH],
    len: usize,
}

impl WindowOrder {
    fn as_slice(&self) -> &[usize] {
        &self.slots[..self.len]
    }
}

impl std::ops::Deref for WindowOrder {
    type Target = [usize];

    fn deref(&self) -> &[usize] {
        self.as_slice()
    }
}

impl<const N: usize> PartialEq<[usize; N]> for WindowOrder {
    fn eq(&self, other: &[usize; N]) -> bool {
        self.as_slice() == other.as_slice()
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
    let mut heights = [0usize; WIDTH];
    for (position, row) in rows.iter().enumerate().rev() {
        let mut tail = 0;
        for successor in position + 1..rows.len() {
            if conflict(row, &rows[successor]) {
                predecessors[successor] |= 1 << position;
                successors[position] |= 1 << successor;
                tail = tail.max(heights[successor]);
            }
        }
        heights[position] = latency(row) + tail;
    }
    let mut pending = u32::MAX >> (WIDTH - rows.len());
    let mut ready = [0usize; WIDTH];
    let mut cycle = 0;
    let mut order = [0usize; WIDTH];
    let mut order_len = 0;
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
        order[order_len] = next;
        order_len += 1;
        let ready_at = cycle + latency(&rows[next]);
        let mut rem = successors[next];
        while rem != 0 {
            let successor = rem.trailing_zeros() as usize;
            rem &= rem - 1;
            ready[successor] = ready[successor].max(ready_at);
        }
        cycle += 1;
    }
    order[..order_len]
        .iter()
        .copied()
        .ne(0..rows.len())
        .then_some(WindowOrder {
            slots: order,
            len: order_len,
        })
}

// Independently check each inversion by walking register uses and definitions.
// Keep the final flag clobber fixed outside the permutation.
fn valid(rows: &[SelectedInstruction], order: &[usize]) -> bool {
    if rows.len() != order.len() || rows.len() > WIDTH {
        return false;
    }
    let mut seen = 0u32;
    for &position in order {
        let Some(row) = rows.get(position) else {
            return false;
        };
        if seen & (1 << position) != 0 {
            return false;
        }
        for (index, earlier) in rows[..position].iter().enumerate() {
            if seen & (1 << index) == 0
                && (earlier.vreg_defs().any(|value| {
                    row.vreg_uses()
                        .chain(row.vreg_defs())
                        .any(|other| other == value)
                }) || earlier
                    .vreg_uses()
                    .any(|value| row.vreg_defs().any(|other| other == value)))
            {
                return false;
            }
        }
        seen |= 1 << position;
    }
    true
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
    let mut original: Vec<SelectedInstruction> = Vec::new();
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
        if function.blocks.len() != 1 || function.blocks[0].instructions.len() > 1024 {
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
                original.clear();
                original.extend_from_slice(&instructions[start..start + order.len]);
                for (index, &source) in order.as_slice().iter().enumerate() {
                    instructions[start + index].clone_from(&original[source]);
                }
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
}
