// Checks machine-effect, implicit-unit, and dead-scratch/auxiliary-operand predicates
// used by `SelectedInstructionPairRule` to admit or reject literal-fold rewrites.

use super::*;

pub(crate) fn indexed_pointer_read_matches(
    consumer: &MachineAlternative,
    rewritten: &MachineAlternative,
    index_operand: u16,
) -> bool {
    let (
        MachineEncodedMemoryEffect::ReadIndexedPointerV1 {
            pointer_operand,
            index_operand: index,
            byte_count,
        },
        MachineEncodedMemoryEffect::ReadPointerV1 {
            pointer_operand: rewritten_pointer,
            byte_count: rewritten_bytes,
        },
    ) = (consumer.encoded.memory, rewritten.encoded.memory)
    else {
        return false;
    };
    index == index_operand
        && pointer_operand == rewritten_pointer
        && byte_count == rewritten_bytes
        && consumer.encoded.stack == rewritten.encoded.stack
        && consumer.encoded.trap == rewritten.encoded.trap
        && consumer.encoded.control == rewritten.encoded.control
        && consumer.encoded.implicit_unit_uses.is_empty()
        && consumer
            .encoded
            .implicit_unit_defs
            .iter()
            .all(|unit| rewritten.encoded.implicit_unit_defs.contains(unit))
        && rewritten.encoded.implicit_unit_uses.is_empty()
        && rewritten.encoded.implicit_unit_clobbers.is_empty()
}

pub(crate) fn implicit_defs_covered(
    consumer: &MachineAlternative,
    rewritten: &MachineEffectDeclaration,
) -> bool {
    rewritten.alternatives.iter().all(|alternative| {
        consumer
            .encoded
            .implicit_unit_defs
            .iter()
            .all(|unit| alternative.encoded.implicit_unit_defs.contains(unit))
    })
}

pub(crate) fn isolated_alternative(alternative: &MachineAlternative) -> bool {
    let encoded = &alternative.encoded;
    encoded.memory == MachineEncodedMemoryEffect::NoneV1
        && encoded.stack == MachineEncodedStackEffect::UnchangedV1
        && encoded.trap == MachineEncodedTrapBehavior::NeverV1
        && encoded.control == MachineEncodedControlEffect::FallThroughV1
}

pub(crate) fn fault_discharged_alternative(alternative: &MachineAlternative) -> bool {
    let encoded = &alternative.encoded;
    encoded.memory == MachineEncodedMemoryEffect::NoneV1
        && encoded.stack == MachineEncodedStackEffect::UnchangedV1
        && matches!(
            encoded.trap,
            MachineEncodedTrapBehavior::NeverV1
                | MachineEncodedTrapBehavior::MayArchitecturalFaultV1
        )
        && encoded.control == MachineEncodedControlEffect::FallThroughV1
}

pub(crate) fn implicit_unit_used(function: &SelectedFunction, unit: RegisterUnitId) -> bool {
    function.blocks.iter().any(|block| {
        block_instructions(block).any(|instruction| instruction.implicit_uses.contains(&unit))
    })
}

pub(crate) const fn equality_sensing_reader(kind: SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::MaterializeBooleanEqual
            | SelectedInstructionKind::MaterializeBooleanNotEqual
            | SelectedInstructionKind::ConditionalBranchNonZero
            | SelectedInstructionKind::ConditionalBranchZero
    )
}

// Swapping the two operands of a compare reverses `<`/`>` flags while leaving `==`/`!=`
// unchanged, so a swapped compare is only valid when every live reader of `unit` senses
// equality alone.
pub(crate) fn swapped_unit_readers_equality_only(
    function: &SelectedFunction,
    block_index: usize,
    consumer_index: usize,
    unit: RegisterUnitId,
) -> bool {
    let scan_block = |block: &selected_instructions::SelectedBlock, start: usize| -> Option<bool> {
        for instruction in block_instructions(block).skip(start) {
            if instruction.implicit_uses.contains(&unit)
                && !equality_sensing_reader(instruction.kind)
            {
                return None;
            }
            if instruction.implicit_defs.contains(&unit) || instruction.clobbers.contains(&unit) {
                return Some(true);
            }
        }
        Some(false)
    };

    // Same-block fast path: zero heap allocations whenever the consumer block kills `unit`
    // or immediately rejects an ordering reader.
    let first_block = &function.blocks[block_index];
    let Some(first_killed) = scan_block(first_block, consumer_index + 1) else {
        return false;
    };
    if first_killed {
        return true;
    }

    // Functions up to 64 blocks use a stack bitmask and fixed frontier array to avoid
    // heap-allocating `visited_from_start` and `frontier` on the common small-CFG case.
    let block_count = function.blocks.len();
    if block_count <= 64 {
        let mut visited_mask = 0u64;
        let mut frontier = [0usize; 64];
        let mut frontier_len = 0usize;
        for successor in terminator_successors(&first_block.terminator) {
            let Some(target) = function.block_index(successor.block) else {
                return false;
            };
            let bit = 1u64 << target;
            if (visited_mask & bit) == 0 {
                visited_mask |= bit;
                frontier[frontier_len] = target;
                frontier_len += 1;
            }
        }
        while frontier_len > 0 {
            frontier_len -= 1;
            let current = frontier[frontier_len];
            let block = &function.blocks[current];
            let Some(killed) = scan_block(block, 0) else {
                return false;
            };
            if killed {
                continue;
            }
            for successor in terminator_successors(&block.terminator) {
                let Some(target) = function.block_index(successor.block) else {
                    return false;
                };
                let bit = 1u64 << target;
                if (visited_mask & bit) == 0 {
                    visited_mask |= bit;
                    frontier[frontier_len] = target;
                    frontier_len += 1;
                }
            }
        }
        return true;
    }

    let mut visited_from_start = vec![false; block_count];
    let mut frontier = Vec::new();
    for successor in terminator_successors(&first_block.terminator) {
        let Some(target) = function.block_index(successor.block) else {
            return false;
        };
        if !visited_from_start[target] {
            visited_from_start[target] = true;
            frontier.push(target);
        }
    }
    while let Some(current) = frontier.pop() {
        let block = &function.blocks[current];
        let Some(killed) = scan_block(block, 0) else {
            return false;
        };
        if killed {
            continue;
        }
        for successor in terminator_successors(&block.terminator) {
            let Some(target) = function.block_index(successor.block) else {
                return false;
            };
            if !visited_from_start[target] {
                visited_from_start[target] = true;
                frontier.push(target);
            }
        }
    }
    true
}

pub(crate) fn dead_scratch(function: &SelectedFunction, operands: &[SelectedOperand]) -> bool {
    operands.iter().all(|operand| {
        operand.access == RegisterOperandAccess::Def
            && dropped_def_is_dead(function, operand.virtual_register)
    })
}

pub(crate) fn auxiliary_uses(function: &SelectedFunction, operands: &[SelectedOperand]) -> bool {
    operands.iter().all(|operand| {
        operand.access == RegisterOperandAccess::Use
            && auxiliary_zero_defined(function, operand.virtual_register)
    })
}

pub(crate) fn droppable_tail(function: &SelectedFunction, operands: &[SelectedOperand]) -> bool {
    operands.iter().all(|operand| match operand.access {
        RegisterOperandAccess::Use => auxiliary_zero_defined(function, operand.virtual_register),
        RegisterOperandAccess::Def => dropped_def_is_dead(function, operand.virtual_register),
        _ => false,
    })
}

fn auxiliary_zero_defined(function: &SelectedFunction, register: VirtualRegisterId) -> bool {
    let mut definitions = function.instructions().filter(|instruction| {
        instruction.operands.iter().any(|operand| {
            operand.access == RegisterOperandAccess::Def && operand.virtual_register == register
        })
    });
    // `Iterator::all` returns true vacuously on an empty iterator, so we track
    // `saw_definition` explicitly to reject undefined virtual registers.
    let mut saw_definition = false;
    definitions.all(|instruction| {
        saw_definition = true;
        matches!(
            instruction.kind,
            SelectedInstructionKind::MaterializeI64 {
                value: selected_instructions::SelectedInt64Immediate::UNSIGNED_ZERO
            }
        )
    }) && saw_definition
}

fn dropped_def_is_dead(function: &SelectedFunction, register: VirtualRegisterId) -> bool {
    crate::selected_rewrites::rewrites::register_occurs_once(function, register)
}
