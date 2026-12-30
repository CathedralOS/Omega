// Support module for `pressure_order`: shortens the loop-carried XOR critical
// path before a serial scalar leaf call by swapping two already-live
// block-parameter inputs of a private XOR chain without moving any instructions.
use super::{
    Kind, SelectedCallTarget, SelectedFunction, SelectedInstruction, SelectedTerminator,
    VirtualRegisterOrigin, movable,
};
use selected_instructions::{
    SelectedBlock, SelectedValueTransport, VirtualRegisterId, compaction::successor_registers,
    terminator_instruction, terminator_successors,
};

#[cfg(test)]
#[path = "feedback/tests.rs"]
mod tests;

/// Charge both discovery and validation to the existing pass budget.
pub(super) fn extent(function: &SelectedFunction) -> Option<u64> {
    if !(2..=32).contains(&function.blocks.len())
        || function.virtual_registers.len() > 256
        || function.calls.is_empty()
        || function.calls.len() > 8
        || !function.memory_accesses.is_empty()
        || !function.outgoing_arguments.is_empty()
        || !function.normalized_foreign_calls.is_empty()
        || !function.boundary_settlements.is_empty()
        || !function.ids_are_positions()
    {
        return None;
    }
    let rows: usize = function
        .blocks
        .iter()
        .map(|block| block.instructions.len() + 1)
        .sum();
    (rows <= 256
        && function
            .instructions()
            .filter(|row| row.kind == Kind::BitwiseXorI64)
            .nth(1)
            .is_some())
    .then_some((rows + function.virtual_registers.len()) as u64)
}

pub(super) fn plan(
    function: &SelectedFunction,
    functions: &[SelectedFunction],
) -> Option<SelectedFunction> {
    for block in &function.blocks {
        let rows = &block.instructions;
        if rows.len() > 32
            || rows
                .iter()
                .filter(|row| row.kind == Kind::BitwiseXorI64)
                .take(2)
                .count()
                < 2
        {
            continue;
        }
        let Some((first, early, last, late)) = exchange(function, block, functions) else {
            continue;
        };
        let mut candidate = function.clone();
        let changed = &mut candidate.block_mut(block.id)?.instructions;
        changed[first].operands[early].virtual_register =
            rows[last].operands[late].virtual_register;
        changed[last].operands[late].virtual_register =
            rows[first].operands[early].virtual_register;
        return Some(candidate);
    }
    None
}

fn exchange(
    function: &SelectedFunction,
    block: &SelectedBlock,
    functions: &[SelectedFunction],
) -> Option<(usize, usize, usize, usize)> {
    let rows = &block.instructions;
    let first = rows
        .iter()
        .position(|row| row.kind == Kind::BitwiseXorI64)?;
    let last = rows
        .iter()
        .rposition(|row| row.kind == Kind::BitwiseXorI64)?;
    let window = &rows[first..=last];
    if first == last
        || !window.iter().all(|row| {
            matches!(
                row.kind,
                Kind::ShiftRightU64Immediate { .. } | Kind::CopyI64
            ) || (row.kind == Kind::BitwiseXorI64 && movable(row, function))
        })
    {
        return None;
    }
    let output = rows[last].operands[2].virtual_register;
    let (call_offset, call) = rows[last + 1..].iter().enumerate().find(|(_, row)| {
        !matches!(
            row.kind,
            Kind::CopyI64 | Kind::ShiftRightU64Immediate { .. }
        )
    })?;
    let Kind::CallScalar {
        target: SelectedCallTarget::Machine(machine),
    } = call.kind
    else {
        return None;
    };
    let index = machine
        .get()
        .checked_sub(1)
        .and_then(|value| usize::try_from(value).ok())
        .filter(|&slot| {
            functions
                .get(slot)
                .is_some_and(|callee| callee.machine == machine)
        })
        .or_else(|| {
            functions
                .binary_search_by_key(&machine, |callee| callee.machine)
                .ok()
        })?;
    // Match the physical argument view, including ABIs with hidden inputs.
    let argument = call
        .operands
        .iter()
        .find(|operand| operand.access.reads() && operand.virtual_register == output)?
        .fixed_view?;
    if !has_serial_work(&functions[index], argument) {
        return None;
    }
    let feedback = carried_input(function, block, last + 1 + call_offset)?;
    let early = rows[first].operands[..2]
        .iter()
        .position(|operand| operand.virtual_register == feedback)?;
    let mut partial = rows[first].operands[2].virtual_register;
    let mut late = None;
    for row in &window[1..] {
        if row.kind != Kind::BitwiseXorI64 {
            continue;
        }
        let other = 1 - row.operands[..2]
            .iter()
            .position(|operand| operand.virtual_register == partial)?;
        late = Some(other);
        partial = row.operands[2].virtual_register;
    }
    let late = late?;
    let independent = rows[last].operands[late].virtual_register;
    // Both leaves must already be loop inputs. An instruction-local
    // producer might be unavailable at the earlier position.
    let header = |value| {
        let VirtualRegisterOrigin::BlockParameter { block, .. } =
            function.virtual_register(value)?.origin
        else {
            return None;
        };
        Some(block)
    };
    if window
        .iter()
        .flat_map(|row| row.vreg_uses())
        .filter(|&value| value == feedback)
        .count()
        != 1
        || independent == feedback
        || header(independent)? != header(feedback)?
        || !private_chain(function, window, feedback, independent)
    {
        return None;
    }
    Some((first, early, last, late))
}

// Count every mention, including terminators and edge transports. Each
// intermediate must have exactly its own definition and the next XOR use.
// Neither exchanged register may be overwritten anywhere in the window.
fn private_chain(
    function: &SelectedFunction,
    window: &[SelectedInstruction],
    feedback: VirtualRegisterId,
    independent: VirtualRegisterId,
) -> bool {
    let Some((_, prefix)) = window.split_last() else {
        return false;
    };
    for row in window {
        if row
            .vreg_defs()
            .any(|value| value == feedback || value == independent)
        {
            return false;
        }
    }
    let mut mentions = [0u16; 256];
    for row in function.instructions_and_terminators() {
        for operand in &row.operands {
            let slot = &mut mentions[operand.virtual_register.0 as usize];
            *slot = slot.saturating_add(1);
        }
    }
    for block in &function.blocks {
        for edge in terminator_successors(&block.terminator) {
            successor_registers(edge, |_, value| {
                let slot = &mut mentions[value.0 as usize];
                *slot = slot.saturating_add(1);
            });
        }
    }
    for row in prefix {
        if row.kind == Kind::BitwiseXorI64 {
            let result = row.operands[2].virtual_register;
            if mentions[result.0 as usize] != 2
                || function.virtual_registers[result.0 as usize]
                    .definition_site
                    .is_some()
                || !matches!(function.virtual_registers[result.0 as usize].origin,
                    VirtualRegisterOrigin::InstructionScratch {instruction,..} if instruction == row.id)
            {
                return false;
            }
        }
    }
    true
}

fn copy_source(
    rows: &[SelectedInstruction],
    mut value: VirtualRegisterId,
) -> Option<VirtualRegisterId> {
    for row in rows.iter().rev() {
        if row.vreg_defs().any(|result| result == value) {
            if row.kind != Kind::CopyI64 {
                return None;
            }
            value = row.vreg_uses().next()?;
        }
    }
    Some(value)
}

fn carried_input(
    function: &SelectedFunction,
    block: &SelectedBlock,
    call_position: usize,
) -> Option<VirtualRegisterId> {
    let SelectedTerminator::Jump { successor, .. } = &block.terminator else {
        return None;
    };
    let edge = function.block(successor.block)?;
    let SelectedTerminator::Jump { successor, .. } = &edge.terminator else {
        return None;
    };
    if successor.bindings.len() > 32 || edge.instructions.len() > 64 {
        return None;
    }
    let header = function.block(successor.block)?;
    if !terminator_successors(&header.terminator)
        .iter()
        .any(|edge| edge.block == block.id)
    {
        return None;
    }
    let result = block.instructions[call_position].vreg_defs().next()?;
    let tail = &block.instructions[call_position + 1..];
    successor.bindings.iter().find_map(|binding| {
        let SelectedValueTransport::Registers {
            argument,
            parameter,
        } = binding.transport
        else {
            return None;
        };
        let source = copy_source(&edge.instructions, argument)?;
        (copy_source(tail, source)? == result).then_some(parameter)
    })
}

// Follow the returned word through a small, straight-line scalar leaf.
// A parameter consumed only by the final OR does not qualify.
fn has_serial_work(callee: &SelectedFunction, argument: register_model::RegisterViewId) -> bool {
    if callee.blocks.len() != 1
        || callee.virtual_registers.len() > 64
        || callee.blocks[0].instructions.len() > 32
        || !callee.ids_are_positions()
    {
        return false;
    }
    let block = &callee.blocks[0];
    if !matches!(block.terminator, SelectedTerminator::Return { .. }) {
        return false;
    }
    const UNSET_DEPTH: u8 = u8::MAX;
    let mut depths = [UNSET_DEPTH; 64];
    for register in &callee.virtual_registers {
        if register.entry_fixed_view == Some(argument)
            && matches!(
                register.origin,
                VirtualRegisterOrigin::EntryParameter { .. }
            )
        {
            depths[register.id.0 as usize] = 0;
        }
    }
    for row in &block.instructions {
        let cost = if row.kind == Kind::CopyI64 {
            0u8
        } else if matches!(
            row.kind,
            Kind::BitwiseAndI64Immediate { .. }
                | Kind::ShiftRightU64Immediate { .. }
                | Kind::BitwiseOrI64
        ) {
            1u8
        } else {
            return false;
        };
        let mut best_depth = UNSET_DEPTH;
        for value in row.vreg_uses() {
            let depth = depths[value.0 as usize];
            if depth != UNSET_DEPTH && (best_depth == UNSET_DEPTH || depth > best_depth) {
                best_depth = depth;
            }
        }
        let next_depth = if best_depth == UNSET_DEPTH {
            UNSET_DEPTH
        } else {
            best_depth.saturating_add(cost).min(UNSET_DEPTH - 1)
        };
        for result in row.vreg_defs() {
            depths[result.0 as usize] = next_depth;
        }
    }
    terminator_instruction(&block.terminator)
        .vreg_uses()
        .any(|value| {
            let depth = depths[value.0 as usize];
            depth != UNSET_DEPTH && depth >= 2
        })
}
