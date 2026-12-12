//! Track one physical address until it is overwritten or the activation returns.
use post_allocation_machine::{
    PhysicalAddressOperation as Op, PhysicalOperandFootprint, PostAllocationMachineFunction,
    PostAllocationMachineInstruction,
};
use register_model::RegisterWriteSemantics;
use selected_instructions::{
    SelectedFunction, SelectedInstructionKind, SelectedTerminator, SelectedValueTransport,
    terminator_successors,
};

fn overwritten(
    inst: &PostAllocationMachineInstruction,
    pointer: &PhysicalOperandFootprint,
) -> bool {
    inst.operands.iter().any(|op| {
        op.view == pointer.view
            && op.write_units == pointer.storage_units
            && matches!(
                op.write_semantics,
                Some(RegisterWriteSemantics::ExactView | RegisterWriteSemantics::ZeroExtendsParent)
            )
    })
}

/// Only a direct load through this pointer is admitted. Copies, conversions,
/// stores of the address, calls, and implicit uses may expose it elsewhere.
fn load_through(
    inst: &PostAllocationMachineInstruction,
    pointer: &PhysicalOperandFootprint,
) -> bool {
    let Some(
        Op::Load8 { base_operand, .. }
        | Op::Load16 { base_operand, .. }
        | Op::Load32 { base_operand, .. }
        | Op::Load64 { base_operand, .. }
        | Op::LoadIndexed { base_operand, .. }
        | Op::Load8Indexed { base_operand, .. }
        | Op::LoadScaledIndex { base_operand, .. },
    ) = inst.address()
    else {
        return false;
    };
    inst.operand_footprint(base_operand).is_some_and(|op| {
        op.view == pointer.view && op.virtual_register == pointer.virtual_register
    }) && inst.operands.iter().all(|op| {
        op.operand == base_operand
            || !op
                .read_units
                .iter()
                .any(|unit| pointer.storage_units.contains(unit))
    })
}

fn enqueue_successors(
    selected: &SelectedFunction,
    block: usize,
    pointer: &PhysicalOperandFootprint,
    visited: &mut Vec<bool>,
    pending: &mut Vec<usize>,
    block_count: usize,
) -> Option<()> {
    let term = &selected.blocks[block].terminator;
    if let SelectedTerminator::Return { instruction, .. } = term
        && matches!(
            instruction.kind,
            SelectedInstructionKind::ReturnUnit | SelectedInstructionKind::ReturnScalar
        )
    {
        // All return operands were checked above. No later instruction in
        // this invocation can consume the old bits left in the register.
        return Some(());
    }
    let successors = terminator_successors(term);
    if successors.is_empty() {
        return None;
    }
    if visited.is_empty() {
        visited.resize(block_count, false);
        pending.reserve(successors.len());
    }
    for edge in successors {
        if edge.bindings.iter().any(|binding| {
            matches!(
                binding.transport,
                SelectedValueTransport::Registers { argument, .. }
                    if argument == pointer.virtual_register
            )
        }) {
            return None;
        }
        let next = selected.block_index(edge.block)?;
        if !visited[next] {
            visited[next] = true;
            pending.push(next);
        }
    }
    Some(())
}

pub(super) fn confined_reads(
    function: &PostAllocationMachineFunction,
    selected: &SelectedFunction,
    origin: usize,
    point: usize,
) -> Option<Vec<usize>> {
    let [pointer] = function.blocks[origin].instructions[point]
        .operands
        .as_ref()
    else {
        return None;
    };
    let units = pointer.storage_units.as_slice();
    if units.is_empty() || pointer.write_units.as_slice() != units {
        return None;
    }
    let mut reads = Vec::new();
    let mut budget = 4096usize;
    let mut killed = false;
    for (i, inst) in function.blocks[origin]
        .instructions
        .iter()
        .enumerate()
        .skip(point + 1)
    {
        budget = budget.checked_sub(1)?;
        if units.iter().any(|u| inst.implicit_unit_uses.contains(u)) {
            return None;
        }
        if units.iter().any(|u| inst.unit_uses.contains(u)) {
            if !load_through(inst, pointer) {
                return None;
            }
            reads.push(i);
        }
        if overwritten(inst, pointer) {
            killed = true;
            break;
        }
        if units
            .iter()
            .any(|u| inst.unit_defs.contains(u) || inst.unit_clobbers.contains(u))
        {
            return None;
        }
    }
    if killed {
        return Some(reads);
    }
    let mut visited = Vec::new();
    let mut pending = Vec::new();
    enqueue_successors(
        selected,
        origin,
        pointer,
        &mut visited,
        &mut pending,
        function.blocks.len(),
    )?;
    while let Some(block) = pending.pop() {
        let mut block_killed = false;
        for inst in &function.blocks[block].instructions {
            budget = budget.checked_sub(1)?;
            if units
                .iter()
                .any(|u| inst.implicit_unit_uses.contains(u) || inst.unit_uses.contains(u))
            {
                return None;
            }
            if overwritten(inst, pointer) {
                block_killed = true;
                break;
            }
            if units
                .iter()
                .any(|u| inst.unit_defs.contains(u) || inst.unit_clobbers.contains(u))
            {
                return None;
            }
        }
        if block_killed {
            continue;
        }
        enqueue_successors(
            selected,
            block,
            pointer,
            &mut visited,
            &mut pending,
            function.blocks.len(),
        )?;
    }
    Some(reads)
}
