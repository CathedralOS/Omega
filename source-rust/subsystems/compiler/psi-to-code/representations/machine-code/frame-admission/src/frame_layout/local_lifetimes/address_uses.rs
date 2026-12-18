//! Track one physical address until it is overwritten or the activation returns.
use post_allocation_machine::{
    PhysicalAddressOperation as Op, PhysicalOperandFootprint, PostAllocationMachineFunction,
    PostAllocationMachineInstruction,
};
use register_model::{RegisterUnitId, RegisterWriteSemantics};
use selected_instructions::{
    SelectedFunction, SelectedInstructionKind, SelectedTerminator, SelectedValueTransport,
    terminator_successors,
};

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
    inst.operands.iter().any(|op| {
        op.view == pointer.view
            && op.write_units == pointer.storage_units
            && matches!(
                op.write_semantics,
                Some(RegisterWriteSemantics::ExactView | RegisterWriteSemantics::ZeroExtendsParent)
            )
    })
}

/// The pointer must occur only as the base. Storing the address itself
/// or using it as the index can expose it outside this access.
fn reads_only_as_base(
    base_operand: u16,
    inst: &PostAllocationMachineInstruction,
    pointer: &PhysicalOperandFootprint,
    pointer_units: &PointerUnitMask<'_>,
) -> bool {
    inst.operand_footprint(base_operand).is_some_and(|op| {
        op.view == pointer.view && op.virtual_register == pointer.virtual_register
    }) && inst
        .operands
        .iter()
        .all(|op| op.operand == base_operand || !pointer_units.intersects(&op.read_units))
}

const INLINE_VISITED_LIMIT: usize = 128;
const INLINE_PENDING_LIMIT: usize = 16;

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

pub(super) fn confined_accesses(
    function: &PostAllocationMachineFunction,
    selected: &SelectedFunction,
    origin: usize,
    point: usize,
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
            let (base, start, end, write) = match inst.address() {
                Some(
                    Op::Load8 { base_operand, .. }
                    | Op::Load16 { base_operand, .. }
                    | Op::Load32 { base_operand, .. }
                    | Op::Load64 { base_operand, .. }
                    | Op::LoadIndexed { base_operand, .. }
                    | Op::Load8Indexed { base_operand, .. }
                    | Op::LoadScaledIndex { base_operand, .. },
                ) => (base_operand, 0, size, false),
                Some(Op::Store {
                    base_operand,
                    byte_offset: displacement,
                    byte_size,
                }) if !indexed && byte_size != 0 => {
                    let start = byte_offset.checked_add(displacement)?;
                    let end = start.checked_add(u32::from(byte_size))?;
                    if end > size {
                        return None;
                    }
                    (base_operand, start, end, true)
                }
                // An in-place index calculation leaves only one address to
                // track. A later load may read any byte of the original home.
                None if !indexed
                    && matches!(
                        selected.blocks[origin].instructions.get(position)?.kind,
                        SelectedInstructionKind::AddShiftedLeftI64 { .. }
                    ) =>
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
                    {
                        return None;
                    }
                    pointer = destination;
                    indexed = true;
                    continue;
                }
                _ => return None,
            };
            if !reads_only_as_base(base, inst, pointer, &pointer_units) {
                return None;
            }
            accesses.push(super::Access {
                block: origin as u32,
                point: position as u32,
                start,
                end,
                write,
            });
        }
        if overwritten(inst, pointer) {
            killed = true;
            break;
        }
        if pointer_units.intersects(&inst.unit_defs)
            || pointer_units.intersects(&inst.unit_clobbers)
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
        for inst in &function.blocks[block].instructions {
            budget = budget.checked_sub(1)?;
            if pointer_units.intersects(&inst.implicit_unit_uses)
                || pointer_units.intersects(&inst.unit_uses)
            {
                return None;
            }
            if overwritten(inst, pointer) {
                block_killed = true;
                break;
            }
            if pointer_units.intersects(&inst.unit_defs)
                || pointer_units.intersects(&inst.unit_clobbers)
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
        for i in 0..16 {
            pending.push(i);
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
