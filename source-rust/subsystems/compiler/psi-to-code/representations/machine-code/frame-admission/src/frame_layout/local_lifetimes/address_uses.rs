// Support module tracking a materialized local-slot address until overwritten, clobbered, or returned to admit only confined memory and non-escaping call uses.
use post_allocation_machine::{
    PhysicalAddressOperation as Op, PhysicalOperandFootprint, PostAllocationMachineFunction,
    PostAllocationMachineInstruction,
};
use register_model::{RegisterUnitId, RegisterWriteSemantics};
use selected_instructions::{
    LocalStorageSlotId, SelectedCallTarget, SelectedFunction, SelectedInstruction,
    SelectedInstructionId, SelectedInstructionKind, SelectedMemoryAccessRole, SelectedTerminator,
    SelectedValueTransport, terminator_instruction, terminator_successors,
};

// Bitset fast path for register unit IDs < 128, falling back to slice scan only if high units exist.
struct PointerUnitMask<'a> {
    low_mask: u128,
    has_high: bool,
    units: &'a [RegisterUnitId],
}

impl<'a> PointerUnitMask<'a> {
    #[inline]
    fn from_units(units: &'a [RegisterUnitId]) -> Self {
        let mut low_mask = 0u128;
        let mut has_high = false;
        for &unit in units {
            if usize::from(unit.0) < 128 {
                low_mask |= 1u128 << unit.0;
            } else {
                has_high = true;
            }
        }
        Self {
            low_mask,
            has_high,
            units,
        }
    }

    #[inline]
    fn contains(&self, unit: RegisterUnitId) -> bool {
        if usize::from(unit.0) < 128 {
            (self.low_mask & (1u128 << unit.0)) != 0
        } else {
            self.has_high && self.units.contains(&unit)
        }
    }

    #[inline]
    fn intersects(&self, other: &[RegisterUnitId]) -> bool {
        other.iter().any(|&unit| self.contains(unit))
    }
}

fn overwritten(
    inst: &PostAllocationMachineInstruction,
    pointer: &PhysicalOperandFootprint,
) -> bool {
    inst.operands.iter().any(|operand| {
        operand.view == pointer.view
            && operand.write_units == pointer.storage_units
            && matches!(
                operand.write_semantics,
                Some(RegisterWriteSemantics::ExactView | RegisterWriteSemantics::ZeroExtendsParent)
            )
    })
}

fn fully_clobbered(
    inst: &PostAllocationMachineInstruction,
    pointer: &PhysicalOperandFootprint,
) -> bool {
    !pointer.storage_units.is_empty()
        && pointer.storage_units.iter().all(|unit| {
            inst.unit_clobbers.contains(unit) || inst.implicit_unit_clobbers.contains(unit)
        })
}

fn in_place_pointer_copy<'a>(
    inst: &'a PostAllocationMachineInstruction,
    selected_inst: &SelectedInstruction,
    pointer: &PhysicalOperandFootprint,
    pointer_units: &PointerUnitMask<'_>,
) -> Option<&'a PhysicalOperandFootprint> {
    if selected_inst.kind != SelectedInstructionKind::CopyI64 {
        return None;
    }
    let [source, destination] = inst.operands.as_ref() else {
        return None;
    };
    if !operand_matches_pointer(source, pointer)
        || destination.view != pointer.view
        || destination.storage_units != pointer.storage_units
        || destination.write_units != pointer.storage_units
        || destination.write_semantics != Some(RegisterWriteSemantics::ExactView)
        || pointer_units.intersects(&inst.unit_clobbers)
        || pointer_units.intersects(&inst.implicit_unit_clobbers)
    {
        return None;
    }
    Some(destination)
}

/// The pointer must occur only as the base. Storing the address itself
/// or using it as the index can expose it outside this access.
fn operand_matches_pointer(
    operand: &PhysicalOperandFootprint,
    pointer: &PhysicalOperandFootprint,
) -> bool {
    operand.view == pointer.view && operand.read_units == pointer.storage_units
}

fn reads_only_as_base(
    base_operand: u16,
    inst: &PostAllocationMachineInstruction,
    pointer: &PhysicalOperandFootprint,
    pointer_units: &PointerUnitMask<'_>,
) -> bool {
    inst.operand_footprint(base_operand)
        .is_some_and(|operand| operand_matches_pointer(operand, pointer))
        && inst.operands.iter().all(|operand| {
            operand.operand == base_operand || !pointer_units.intersects(&operand.read_units)
        })
}

fn has_full_slot_write_access(
    selected: &SelectedFunction,
    instruction_id: SelectedInstructionId,
    slot_byte_size: u32,
) -> bool {
    selected.memory_accesses.iter().any(|access| {
        access.instruction == instruction_id
            && access.byte_offset == 0
            && access.byte_count == slot_byte_size
            && matches!(
                access.role,
                SelectedMemoryAccessRole::WritePlace
                    | SelectedMemoryAccessRole::WriteBacking
                    | SelectedMemoryAccessRole::WriteBackingSpan
                    | SelectedMemoryAccessRole::WriteLocal { .. }
            )
    })
}

fn constant_count_equals(
    selected: &SelectedFunction,
    block: usize,
    position: usize,
    count_operand_index: usize,
    expected_bytes: u32,
) -> bool {
    let Some(selected_inst) = selected.blocks[block].instructions.get(position) else {
        return false;
    };
    let Some(count_operand) = selected_inst.operands.get(count_operand_index) else {
        return false;
    };
    let count_register = count_operand.virtual_register;
    for earlier in selected.blocks[block].instructions[..position].iter().rev() {
        let defines_count = earlier.operands.iter().any(|operand| {
            operand.virtual_register == count_register
                && matches!(
                    operand.access,
                    register_model::RegisterOperandAccess::Def
                        | register_model::RegisterOperandAccess::UseDef
                )
        });
        if defines_count {
            return matches!(
                earlier.kind,
                SelectedInstructionKind::MaterializeI64 {
                    value: semantic_vocabulary::IntegerValue::Unsigned(bytes),
                } if bytes == u128::from(expected_bytes)
            ) || matches!(
                earlier.kind,
                SelectedInstructionKind::MaterializeI64 {
                    value: semantic_vocabulary::IntegerValue::Signed(bytes),
                } if bytes == i128::from(expected_bytes)
            );
        }
    }
    false
}

/// Admit only confined memory and non-escaping internal call uses through this pointer.
#[allow(clippy::too_many_arguments)]
fn classify_pointer_use(
    inst: &PostAllocationMachineInstruction,
    selected_inst: &SelectedInstruction,
    selected: &SelectedFunction,
    block: usize,
    position: usize,
    pointer: &PhysicalOperandFootprint,
    pointer_units: &PointerUnitMask<'_>,
    slot: LocalStorageSlotId,
    base_offset: u32,
    slot_byte_size: u32,
    in_origin_block: bool,
    indexed: bool,
) -> Option<(u32, u32, bool)> {
    match inst.address() {
        Some(
            Op::Load8 { base_operand, .. }
            | Op::Load16 { base_operand, .. }
            | Op::Load32 { base_operand, .. }
            | Op::Load64 { base_operand, .. }
            | Op::LoadIndexed { base_operand, .. }
            | Op::Load8Indexed { base_operand, .. }
            | Op::LoadScaledIndex { base_operand, .. }
            | Op::LoadPacked { base_operand, .. }
            | Op::CompareMemI64 { base_operand, .. }
            | Op::CompareMemI64Immediate { base_operand, .. }
            | Op::AddMemI64 { base_operand, .. },
        ) => {
            return reads_only_as_base(base_operand, inst, pointer, pointer_units).then_some((
                0,
                slot_byte_size,
                false,
            ));
        }
        Some(Op::Store {
            base_operand,
            byte_offset,
            byte_size,
        }) => {
            if !reads_only_as_base(base_operand, inst, pointer, pointer_units) {
                return None;
            }
            if in_origin_block && !indexed {
                let start = base_offset.checked_add(byte_offset)?;
                let end = start.checked_add(u32::from(byte_size))?;
                if byte_size == 0 || end > slot_byte_size {
                    return None;
                }
                return Some((start, end, true));
            }
            return Some((0, slot_byte_size, false));
        }
        Some(Op::StorePacked {
            base_operand,
            byte_offset,
            width,
        }) => {
            if !reads_only_as_base(base_operand, inst, pointer, pointer_units) {
                return None;
            }
            if in_origin_block && !indexed {
                let start = base_offset.checked_add(byte_offset)?;
                let end = start.checked_add(u32::from(width.byte_size()))?;
                if end > slot_byte_size {
                    return None;
                }
                return Some((start, end, true));
            }
            return Some((0, slot_byte_size, false));
        }
        Some(Op::StoreIndexed { base_operand, .. }) => {
            return reads_only_as_base(base_operand, inst, pointer, pointer_units).then_some((
                0,
                slot_byte_size,
                false,
            ));
        }
        Some(
            Op::AccessorScalarAccess { .. }
            | Op::SaveFloatingControl { .. }
            | Op::RestoreFloatingControl { .. }
            | Op::HostedWriteByteI32 { .. }
            | Op::AddressOffset { .. }
            | Op::Store64 { .. }
            | Op::LoadFrame { .. }
            | Op::StoreFrame { .. }
            | Op::FrameAddress { .. },
        ) => return None,
        None => {}
    }

    if indexed {
        return None;
    }

    if matches!(
        selected_inst.kind,
        SelectedInstructionKind::ZeroBytes | SelectedInstructionKind::VectorZeroBytes
    ) {
        if !reads_only_as_base(0, inst, pointer, pointer_units) {
            return None;
        }
        let full_write = in_origin_block
            && base_offset == 0
            && (has_full_slot_write_access(selected, selected_inst.id, slot_byte_size)
                || constant_count_equals(selected, block, position, 1, slot_byte_size));
        return Some((0, slot_byte_size, full_write));
    }
    if matches!(
        selected_inst.kind,
        SelectedInstructionKind::CopyBytes | SelectedInstructionKind::VectorCopyBytes
    ) {
        let reads_source = inst
            .operand_footprint(0)
            .is_some_and(|operand| pointer_units.intersects(&operand.read_units));
        let reads_dest = inst
            .operand_footprint(1)
            .is_some_and(|operand| pointer_units.intersects(&operand.read_units));
        let reads_other = inst.operands.iter().any(|operand| {
            operand.operand != 0
                && operand.operand != 1
                && pointer_units.intersects(&operand.read_units)
        });
        if reads_other || (reads_source && reads_dest) {
            return None;
        }
        if reads_source {
            let source_matches = inst
                .operand_footprint(0)
                .is_some_and(|operand| operand_matches_pointer(operand, pointer));
            return source_matches.then_some((0, slot_byte_size, false));
        }
        if reads_dest {
            let dest_matches = inst
                .operand_footprint(1)
                .is_some_and(|operand| operand_matches_pointer(operand, pointer));
            if !dest_matches {
                return None;
            }
            let full_write = in_origin_block
                && base_offset == 0
                && (has_full_slot_write_access(selected, selected_inst.id, slot_byte_size)
                    || constant_count_equals(selected, block, position, 2, slot_byte_size));
            return Some((0, slot_byte_size, full_write));
        }
        return None;
    }
    if matches!(
        selected_inst.kind,
        SelectedInstructionKind::CallUnit {
            target: SelectedCallTarget::Machine(_),
        } | SelectedInstructionKind::CallScalar {
            target: SelectedCallTarget::Machine(_),
        } | SelectedInstructionKind::CallAggregate {
            target: SelectedCallTarget::Machine(_),
        }
    ) {
        let call_contract = selected
            .calls
            .iter()
            .find(|contract| contract.instruction == selected_inst.id)?;
        if call_contract.call.suspension_crossing.is_some()
            || !call_contract.call.descriptor_origins.is_empty()
        {
            return None;
        }
        let mut read_count = 0usize;
        for operand in &inst.operands {
            if pointer_units.intersects(&operand.read_units) {
                if !operand_matches_pointer(operand, pointer) {
                    return None;
                }
                read_count += 1;
            }
        }
        if read_count == 0 {
            return None;
        }
        let is_sret_write = in_origin_block
            && base_offset == 0
            && read_count == 1
            && matches!(
                selected_inst.kind,
                SelectedInstructionKind::CallAggregate { .. }
            )
            && (call_contract
                .call
                .structural_result
                .as_ref()
                .is_some_and(|result| {
                    Some(result.place) == slot.structural_place()
                        && call_contract.owner.operation() == slot.operation()
                })
                || has_full_slot_write_access(selected, selected_inst.id, slot_byte_size));
        return Some((0, slot_byte_size, is_sret_write));
    }
    None
}

const INLINE_VISITED_LIMIT: usize = 128;
const INLINE_PENDING_LIMIT: usize = 16;

// Avoids heap allocation during CFG traversal for functions with <= 128 blocks.
enum VisitedBlocks {
    Inline(u128),
    Large(Vec<bool>),
}

impl VisitedBlocks {
    #[inline]
    fn new(block_count: usize) -> Self {
        if block_count <= INLINE_VISITED_LIMIT {
            Self::Inline(0)
        } else {
            Self::Large(vec![false; block_count])
        }
    }

    #[inline]
    fn mark(&mut self, block: usize) -> bool {
        match self {
            Self::Inline(mask) => {
                let bit = 1u128 << block;
                if (*mask & bit) != 0 {
                    false
                } else {
                    *mask |= bit;
                    true
                }
            }
            Self::Large(bits) => {
                if bits[block] {
                    false
                } else {
                    bits[block] = true;
                    true
                }
            }
        }
    }
}

// Avoids heap allocation when the DFS worklist stays within 16 active blocks.
enum PendingBlocks {
    Inline {
        buf: [usize; INLINE_PENDING_LIMIT],
        len: usize,
    },
    Heap(Vec<usize>),
}

impl PendingBlocks {
    #[inline]
    const fn new() -> Self {
        Self::Inline {
            buf: [0; INLINE_PENDING_LIMIT],
            len: 0,
        }
    }

    #[inline]
    fn push(&mut self, block: usize) {
        match self {
            Self::Inline { buf, len } => {
                if *len < INLINE_PENDING_LIMIT {
                    buf[*len] = block;
                    *len += 1;
                } else {
                    let mut heap = Vec::with_capacity(INLINE_PENDING_LIMIT * 2);
                    heap.extend_from_slice(&buf[..*len]);
                    heap.push(block);
                    *self = Self::Heap(heap);
                }
            }
            Self::Heap(heap) => heap.push(block),
        }
    }

    #[inline]
    fn pop(&mut self) -> Option<usize> {
        match self {
            Self::Inline { buf, len } => {
                if *len == 0 {
                    None
                } else {
                    *len -= 1;
                    Some(buf[*len])
                }
            }
            Self::Heap(heap) => heap.pop(),
        }
    }
}

fn enqueue_successors(
    selected: &SelectedFunction,
    block: usize,
    pointer: &PhysicalOperandFootprint,
    visited: &mut Option<VisitedBlocks>,
    pending: &mut PendingBlocks,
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
    let visited = visited.get_or_insert_with(|| VisitedBlocks::new(block_count));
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
        if visited.mark(next) {
            pending.push(next);
        }
    }
    Some(())
}

fn selected_instruction_at(
    selected: &SelectedFunction,
    block: usize,
    point: usize,
) -> Option<&SelectedInstruction> {
    let selected_block = &selected.blocks[block];
    if point < selected_block.instructions.len() {
        Some(&selected_block.instructions[point])
    } else if point == selected_block.instructions.len() {
        Some(terminator_instruction(&selected_block.terminator))
    } else {
        None
    }
}

pub(super) fn confined_accesses(
    function: &PostAllocationMachineFunction,
    selected: &SelectedFunction,
    origin: usize,
    point: usize,
    slot: LocalStorageSlotId,
    byte_offset: u32,
    size: u32,
) -> Option<Vec<super::Access>> {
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
    let pointer_units = PointerUnitMask::from_units(units);
    let mut accesses = Vec::new();
    let mut pointer = pointer;
    let mut indexed = false;
    let mut budget = 4096usize;
    let mut killed = false;
    for (position, inst) in function.blocks[origin]
        .instructions
        .iter()
        .enumerate()
        .skip(point + 1)
    {
        budget = budget.checked_sub(1)?;
        if pointer_units.intersects(&inst.implicit_unit_uses) {
            return None;
        }
        if pointer_units.intersects(&inst.unit_uses) {
            let selected_inst = selected_instruction_at(selected, origin, position)?;
            if let Some(destination) =
                in_place_pointer_copy(inst, selected_inst, pointer, &pointer_units)
            {
                pointer = destination;
                continue;
            }
            // An in-place index calculation leaves only one address to
            // track. A later load may read any byte of the original home.
            if inst.address().is_none()
                && !indexed
                && matches!(
                    selected_inst.kind,
                    SelectedInstructionKind::AddShiftedLeftI64 { .. }
                )
            {
                let [_, _, destination] = inst.operands.as_ref() else {
                    return None;
                };
                if !reads_only_as_base(0, inst, pointer, &pointer_units)
                    || destination.view != pointer.view
                    || destination.storage_units.as_slice() != units
                    || destination.write_units.as_slice() != units
                    || destination.write_semantics != Some(RegisterWriteSemantics::ExactView)
                    || pointer_units.intersects(&inst.unit_clobbers)
                    || pointer_units.intersects(&inst.implicit_unit_clobbers)
                {
                    return None;
                }
                pointer = destination;
                indexed = true;
                continue;
            }
            let (start, end, write) = classify_pointer_use(
                inst,
                selected_inst,
                selected,
                origin,
                position,
                pointer,
                &pointer_units,
                slot,
                byte_offset,
                size,
                true,
                indexed,
            )?;
            accesses.push(super::Access {
                block: origin as u32,
                point: position as u32,
                start,
                end,
                write,
            });
        }
        if overwritten(inst, pointer) || fully_clobbered(inst, pointer) {
            killed = true;
            break;
        }
        if pointer_units.intersects(&inst.unit_defs)
            || pointer_units.intersects(&inst.implicit_unit_defs)
            || pointer_units.intersects(&inst.unit_clobbers)
            || pointer_units.intersects(&inst.implicit_unit_clobbers)
        {
            return None;
        }
    }
    if killed {
        return Some(accesses);
    }
    let mut visited = None;
    let mut pending = PendingBlocks::new();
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
        for (position, inst) in function.blocks[block].instructions.iter().enumerate() {
            budget = budget.checked_sub(1)?;
            if pointer_units.intersects(&inst.implicit_unit_uses) {
                return None;
            }
            if pointer_units.intersects(&inst.unit_uses) {
                let selected_inst = selected_instruction_at(selected, block, position)?;
                if let Some(destination) =
                    in_place_pointer_copy(inst, selected_inst, pointer, &pointer_units)
                {
                    pointer = destination;
                    continue;
                }
                let (start, end, write) = classify_pointer_use(
                    inst,
                    selected_inst,
                    selected,
                    block,
                    position,
                    pointer,
                    &pointer_units,
                    slot,
                    byte_offset,
                    size,
                    false,
                    indexed,
                )?;
                accesses.push(super::Access {
                    block: block as u32,
                    point: position as u32,
                    start,
                    end,
                    write,
                });
            }
            if overwritten(inst, pointer) || fully_clobbered(inst, pointer) {
                block_killed = true;
                break;
            }
            if pointer_units.intersects(&inst.unit_defs)
                || pointer_units.intersects(&inst.implicit_unit_defs)
                || pointer_units.intersects(&inst.unit_clobbers)
                || pointer_units.intersects(&inst.implicit_unit_clobbers)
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
    Some(accesses)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn visited_and_pending_blocks_handle_inline_and_overflow() {
        let mut inline_visited = VisitedBlocks::new(128);
        assert!(matches!(inline_visited, VisitedBlocks::Inline(0)));
        assert!(inline_visited.mark(0));
        assert!(!inline_visited.mark(0));
        assert!(inline_visited.mark(127));
        assert!(!inline_visited.mark(127));

        let mut large_visited = VisitedBlocks::new(160);
        assert!(matches!(large_visited, VisitedBlocks::Large(_)));
        assert!(large_visited.mark(0));
        assert!(!large_visited.mark(0));
        assert!(large_visited.mark(159));
        assert!(!large_visited.mark(159));

        let mut pending = PendingBlocks::new();
        for index in 0..16 {
            pending.push(index);
        }
        assert!(matches!(pending, PendingBlocks::Inline { len: 16, .. }));
        pending.push(16);
        assert!(matches!(pending, PendingBlocks::Heap(_)));
        pending.push(17);
        for expected in (0..=17).rev() {
            assert_eq!(pending.pop(), Some(expected));
        }
        assert_eq!(pending.pop(), None);
    }
}
