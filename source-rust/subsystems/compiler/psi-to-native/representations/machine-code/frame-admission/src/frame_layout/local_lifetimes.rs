//! Compiler-private homes with direct, block-local accesses can share storage
//! when every load reads bytes initialized on this visit to the block.
use post_allocation_machine::{PhysicalAddressOperation as Op, PostAllocationMachineFunction};
use selected_instructions::{
    FrameStorageSlotId::Local, LocalStorageSlotId, SelectedLocalStorageSlot,
};

#[derive(Default)]
struct Lifetime {
    block: Option<usize>,
    first: usize,
    last: usize,
    // Sorted, disjoint byte ranges written during this block.
    initialized: Vec<(u32, u32)>,
    pinned: bool,
}

impl Lifetime {
    fn access(&mut self, block: usize, point: usize, range: (u32, u32), write: bool) {
        if self.pinned {
            return;
        }
        if let Some(owner) = self.block {
            if block != owner {
                self.pinned = true;
                return;
            }
        } else {
            self.block = Some(block);
            self.first = point;
        }
        self.last = point;
        let (start, end) = range;
        if write {
            let lo = self.initialized.partition_point(|&(_, b)| b < start);
            let hi = self.initialized.partition_point(|&(a, _)| a <= end);
            let merged = if hi == lo {
                range
            } else {
                (
                    start.min(self.initialized[lo].0),
                    end.max(self.initialized[hi - 1].1),
                )
            };
            self.initialized.splice(lo..hi, [merged]);
        } else if !self
            .initialized
            .iter()
            .any(|&(a, b)| a <= start && end <= b)
        {
            self.pinned = true;
        }
    }

    fn disjoint(&self, other: &Self) -> bool {
        self.block != other.block || self.last < other.first || other.last < self.first
    }
}

/// Return an earlier compatible backing row per overlay. Empty means all
/// homes are private. Structural and ABI homes can be accessed by plans
/// assembled after allocation, independently of symbolic frame operations.
pub fn local_storage_overlays(
    function: &PostAllocationMachineFunction,
    selected: Option<&selected_instructions::SelectedFunction>,
) -> Vec<Option<usize>> {
    let slots = &function.local_storage_slots;
    if slots.len() < 2 {
        return Vec::new();
    }
    let Some(selected) = selected else {
        return Vec::new();
    };
    // Edge transports may refer to a home outside the instruction roster.
    if selected.blocks.iter().any(|block| {
        selected_instructions::terminator_successors(&block.terminator)
            .iter()
            .any(|edge| !edge.structural_bindings.is_empty() || edge.structural_case.is_some())
    }) {
        return Vec::new();
    }
    let direct_structurals = selected.calls.is_empty()
        && selected.normalized_foreign_calls.is_empty()
        && selected.boundary_settlements.is_empty()
        && !super::contains_call(function)
        && selected
            .structural
            .as_ref()
            .is_none_or(|contract| contract.result.is_none());
    let mut order: Vec<_> = slots
        .iter()
        .enumerate()
        .filter_map(|(i, slot)| {
            (matches!(
                slot.id,
                LocalStorageSlotId::Spill { .. }
                    | LocalStorageSlotId::WideScratch { .. }
                    | LocalStorageSlotId::WideScalar { .. }
            ) || (direct_structurals && matches!(slot.id, LocalStorageSlotId::Structural { .. })))
            .then_some((slot.id, i))
        })
        .collect();
    if order.len() < 2 {
        return Vec::new();
    }
    order.sort_unstable();
    let mut spans: Vec<_> = slots.iter().map(|_| Lifetime::default()).collect();
    for (block, body) in function.blocks.iter().enumerate() {
        for (point, inst) in body.instructions.iter().enumerate() {
            let Some(op) = inst.address() else { continue };
            let (slot, offset, width, write) = match op {
                Op::LoadFrame {
                    slot: Local(id),
                    byte_offset,
                    byte_size,
                } => (id, byte_offset, byte_size, false),
                Op::StoreFrame {
                    slot: Local(id),
                    byte_offset,
                    byte_size,
                } => (id, byte_offset, byte_size, true),
                Op::Store64 {
                    slot: Local(id),
                    byte_offset,
                } => (id, byte_offset, 8, true),
                Op::FrameAddress {
                    slot: Local(id), ..
                }
                | Op::SaveFloatingControl { slot: id }
                | Op::RestoreFloatingControl { slot: id }
                | Op::HostedReadByte { slot: id }
                | Op::HostedWriteByteI32 { slot: id } => (id, 0, 0, false),
                Op::LoadFrame { .. }
                | Op::StoreFrame { .. }
                | Op::Store64 { .. }
                | Op::FrameAddress { .. }
                | Op::AccessorScalarAccess { .. }
                | Op::LoadPacked { .. }
                | Op::StorePacked { .. }
                | Op::Store { .. }
                | Op::AddressOffset { .. }
                | Op::LoadScaledIndex { .. }
                | Op::Load8Indexed { .. }
                | Op::LoadIndexed { .. }
                | Op::StoreIndexed { .. }
                | Op::CompareMemI64 { .. }
                | Op::CompareMemI64Immediate { .. }
                | Op::AddMemI64 { .. }
                | Op::Load64 { .. }
                | Op::Load8 { .. }
                | Op::Load16 { .. }
                | Op::Load32 { .. } => continue,
            };
            let Ok(key) = order.binary_search_by_key(&slot, |row| row.0) else {
                continue;
            };
            let i = order[key].1;
            if let Some(end) = offset.checked_add(u32::from(width))
                && width != 0
                && end <= slots[i].byte_size
            {
                spans[i].access(block, point, (offset, end), write);
            } else {
                spans[i].pinned = true;
            }
        }
    }
    color(slots, &spans)
}

fn color(slots: &[SelectedLocalStorageSlot], spans: &[Lifetime]) -> Vec<Option<usize>> {
    let mut backing = vec![None; slots.len()];
    let mut groups: Vec<Vec<usize>> = Vec::new();
    for (i, span) in spans.iter().enumerate() {
        if span.pinned || span.block.is_none() {
            continue;
        }
        if let Some(group) = groups.iter_mut().find(|members| {
            let home = &slots[members[0]];
            home.byte_size >= slots[i].byte_size
                && home.alignment >= slots[i].alignment
                && members.iter().all(|&j| span.disjoint(&spans[j]))
        }) {
            backing[i] = Some(group[0]);
            group.push(i);
        } else {
            groups.push(vec![i]);
        }
    }
    backing
}
