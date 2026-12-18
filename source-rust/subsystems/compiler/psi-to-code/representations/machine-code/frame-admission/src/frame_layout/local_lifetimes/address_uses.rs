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

/// Only a direct load through this pointer is admitted. Copies, conversions,
/// stores of the address, calls, and implicit uses may expose it elsewhere.
fn load_through(
    inst: &PostAllocationMachineInstruction,
    pointer: &PhysicalOperandFootprint,
    pointer_units: &PointerUnitMask<'_>,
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
    let pointer_units = PointerUnitMask::from_units(units);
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
        if pointer_units.intersects(&inst.implicit_unit_uses) {
            return None;
        }
        if pointer_units.intersects(&inst.unit_uses) {
            if !load_through(inst, pointer, &pointer_units) {
                return None;
            }
            reads.push(i);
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
        return Some(reads);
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
    Some(reads)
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
