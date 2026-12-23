// Support module computing backward byte-range liveness for directly accessed local frame homes and coloring disjoint homes onto shared backing slots.
use machine_code::frame_demands::NO_LOCAL_OVERLAY;
use post_allocation_machine::PostAllocationMachineFunction;
use selected_instructions::{
    FrameStorageSlotId::Local, LocalStorageSlotId, SelectedLocalStorageSlot,
};

const NO_INDEX: u32 = NO_LOCAL_OVERLAY;
const BLOCK_FIRST_READ: u8 = 1 << 0;
const BLOCK_FIRST_WRITE: u8 = 1 << 1;
const BLOCK_FIRST_SEEN_MASK: u8 = BLOCK_FIRST_READ | BLOCK_FIRST_WRITE;
const BLOCK_LIVE_IN: u8 = 1 << 2;
const BLOCK_LIVE_OUT: u8 = 1 << 3;

#[derive(Clone, Copy)]
struct Access {
    block: u32,  // Dense block index in function order.
    point: u32,  // Instruction index within `block`.
    start: u32,  // Inclusive byte offset within the local slot.
    end: u32,    // Exclusive byte offset within the local slot.
    write: bool, // True for stores; false for loads.
}

#[derive(Default)]
struct Lifetime {
    accesses: Vec<Access>,
    // Inclusive instruction ranges in block order. A store occupies its
    // instruction even if nobody reads the value.
    occupied: Vec<(u32, u32)>,
    pinned: bool, // When true, this home cannot be overlaid and keeps private storage.
}

#[derive(Default)]
struct LifetimeSolveScratch {
    boundaries: Vec<u32>,
    // Packed per-block state bits: BLOCK_FIRST_READ | BLOCK_FIRST_WRITE | BLOCK_LIVE_IN | BLOCK_LIVE_OUT.
    block_state: Vec<u8>,
    pending: Vec<u32>,
    block_end: Vec<u32>,
    merged: Vec<(u32, u32)>,
}

impl LifetimeSolveScratch {
    fn reset_for_segment(&mut self, block_count: usize) {
        if self.block_state.len() < block_count {
            self.block_state.resize(block_count, 0);
        }
        self.block_state[..block_count].fill(0);
        self.pending.clear();
        if self.block_end.len() < block_count {
            self.block_end.resize(block_count, NO_INDEX);
        }
    }
}

/// Caller-owned reusable buffers for `local_storage_overlays_with_scratch`.
#[derive(Default)]
pub struct LocalOverlayScratch {
    order: Vec<(LocalStorageSlotId, usize)>,
    pred_counts: Vec<u32>,
    offsets: Vec<u32>,
    pred_offsets: Vec<u32>,
    pred_blocks: Vec<u32>,
    spans: Vec<Lifetime>,
    solve_scratch: LifetimeSolveScratch,
    candidates: Vec<u32>,
    group_homes: Vec<u32>,
    group_tails: Vec<u32>,
    group_next_slot: Vec<u32>,
    homes: std::collections::BinaryHeap<std::cmp::Reverse<(u32, u32)>>,
}

struct PredecessorCsr<'a> {
    offsets: &'a [u32],
    blocks: &'a [u32],
}

impl PredecessorCsr<'_> {
    fn block_count(&self) -> usize {
        self.offsets.len().saturating_sub(1)
    }

    fn predecessors_of(&self, block_index: usize) -> &[u32] {
        &self.blocks[self.offsets[block_index] as usize..self.offsets[block_index + 1] as usize]
    }
}

impl Lifetime {
    fn disjoint(&self, other: &Self) -> bool {
        let mut right = other.occupied.iter().peekable();
        for &(start, end) in &self.occupied {
            while right.peek().is_some_and(|range| range.1 < start) {
                right.next();
            }
            if right.peek().is_some_and(|range| range.0 <= end) {
                return false;
            }
        }
        true
    }

    fn solve(
        &mut self,
        predecessors: &PredecessorCsr<'_>,
        offsets: &[u32],
        entry: usize,
        scratch: &mut LifetimeSolveScratch,
    ) {
        if self.pinned || self.accesses.is_empty() {
            return;
        }
        // Order reads (`write == false`) strictly before writes (`write == true`)
        // at the same `(block, point)` so a read-modify-write instruction (or
        // two confined addresses reading and writing the same slot at one site)
        // preserves backward liveness for the read before killing at the write.
        if !self
            .accesses
            .is_sorted_by_key(|access| (access.block, access.point, access.write))
        {
            self.accesses
                .sort_by_key(|access| (access.block, access.point, access.write));
        }
        // Split at access boundaries. All bytes in one segment have the same
        // transfer function, including partially overlapping loads and stores.
        let first_start = self.accesses[0].start;
        let first_end = self.accesses[0].end;
        let uniform_span = self.accesses[1..]
            .iter()
            .all(|access| access.start == first_start && access.end == first_end);
        let boundary_count = if uniform_span {
            if first_start < first_end { 2 } else { 1 }
        } else {
            scratch.boundaries.clear();
            scratch.boundaries.extend(
                self.accesses
                    .iter()
                    .flat_map(|access| [access.start, access.end]),
            );
            if scratch.boundaries.len() > 1
                && !scratch.boundaries.windows(2).all(|pair| pair[0] < pair[1])
            {
                if !scratch.boundaries.is_sorted() {
                    scratch.boundaries.sort_unstable();
                }
                scratch.boundaries.dedup();
            }
            scratch.boundaries.len()
        };
        let block_count = predecessors.block_count();
        // Bound compile-time scratch and work for unusually fragmented homes.
        // Retaining their original private storage preserves all semantics.
        if boundary_count.saturating_mul(self.accesses.len() + block_count) > 1_000_000 {
            self.pinned = true;
            return;
        }
        let segment_count = boundary_count.saturating_sub(1);
        for segment_index in 0..segment_count {
            let byte = if uniform_span {
                first_start
            } else {
                scratch.boundaries[segment_index]
            };
            // `self.accesses` is sorted by `(block, point)`, so accesses in each
            // block are contiguous. If every accessed block's first access to
            // `byte` is a write, no block is live-in or live-out and occupied
            // ranges can be emitted in O(|accesses|) without touching per-block
            // CFG scratch tables.
            let mut has_block_first_read = false;
            let mut last_block = NO_INDEX;
            for access in &self.accesses {
                if access.start <= byte && byte < access.end && access.block != last_block {
                    last_block = access.block;
                    if !access.write {
                        has_block_first_read = true;
                        break;
                    }
                }
            }
            if !has_block_first_read {
                let mut current_block = NO_INDEX;
                let mut current_end = NO_INDEX;
                for access in self.accesses.iter().rev() {
                    if !(access.start <= byte && byte < access.end) {
                        continue;
                    }
                    if access.block != current_block {
                        current_block = access.block;
                        current_end = NO_INDEX;
                    }
                    let point = offsets[access.block as usize] + access.point;
                    if access.write {
                        let end_point = std::mem::replace(&mut current_end, NO_INDEX);
                        self.occupied.push((
                            point,
                            if end_point != NO_INDEX {
                                end_point
                            } else {
                                point
                            },
                        ));
                    } else if current_end == NO_INDEX {
                        current_end = point;
                    }
                }
                continue;
            }
            scratch.reset_for_segment(block_count);
            for access in self
                .accesses
                .iter()
                .filter(|access| access.start <= byte && byte < access.end)
            {
                let block = access.block as usize;
                if (scratch.block_state[block] & BLOCK_FIRST_SEEN_MASK) == 0 {
                    if access.write {
                        scratch.block_state[block] |= BLOCK_FIRST_WRITE;
                    } else {
                        scratch.block_state[block] |= BLOCK_FIRST_READ | BLOCK_LIVE_IN;
                        scratch.pending.push(access.block);
                    }
                }
            }
            while let Some(block_index) = scratch.pending.pop() {
                for &predecessor_index in predecessors.predecessors_of(block_index as usize) {
                    let pred = predecessor_index as usize;
                    let state = scratch.block_state[pred];
                    scratch.block_state[pred] = state | BLOCK_LIVE_OUT;
                    if (state & (BLOCK_LIVE_IN | BLOCK_FIRST_SEEN_MASK)) == 0 {
                        scratch.block_state[pred] |= BLOCK_LIVE_IN;
                        scratch.pending.push(predecessor_index);
                    }
                }
            }
            if (scratch.block_state[entry] & BLOCK_LIVE_IN) != 0 {
                // Incoming bytes may have been established by the ABI.
                self.pinned = true;
                return;
            }
            for block_index in 0..block_count {
                scratch.block_end[block_index] =
                    if (scratch.block_state[block_index] & BLOCK_LIVE_OUT) != 0 {
                        offsets[block_index + 1] - 1
                    } else {
                        NO_INDEX
                    };
            }
            for access in self
                .accesses
                .iter()
                .rev()
                .filter(|access| access.start <= byte && byte < access.end)
            {
                let block = access.block as usize;
                let point = offsets[block] + access.point;
                if access.write {
                    let end_point = std::mem::replace(&mut scratch.block_end[block], NO_INDEX);
                    self.occupied.push((
                        point,
                        if end_point != NO_INDEX {
                            end_point
                        } else {
                            point
                        },
                    ));
                } else if scratch.block_end[block] == NO_INDEX {
                    scratch.block_end[block] = point;
                }
            }
            for (block_index, end_point) in
                scratch.block_end[..block_count].iter().copied().enumerate()
            {
                if end_point != NO_INDEX {
                    self.occupied.push((offsets[block_index], end_point));
                }
            }
        }
        if self.occupied.len() > 1
            && !self
                .occupied
                .windows(2)
                .all(|pair| pair[1].0 > pair[0].1.saturating_add(1))
        {
            if !self.occupied.is_sorted() {
                self.occupied.sort_unstable();
            }
            scratch.merged.clear();
            for (start, end) in self.occupied.drain(..) {
                if let Some(last) = scratch.merged.last_mut()
                    && start <= last.1.saturating_add(1)
                {
                    last.1 = last.1.max(end);
                } else {
                    scratch.merged.push((start, end));
                }
            }
            std::mem::swap(&mut self.occupied, &mut scratch.merged);
        }
    }
}

mod address_uses;
/// Return the compatible backing row for each overlay. Empty means all
/// homes are private. Structural and ABI homes can be accessed by plans
/// assembled after allocation, independently of symbolic frame operations.
pub fn local_storage_overlays(
    function: &PostAllocationMachineFunction,
    selected: Option<&selected_instructions::SelectedFunction>,
) -> Vec<u32> {
    let mut scratch = LocalOverlayScratch::default();
    local_storage_overlays_with_scratch(function, selected, &mut scratch)
}

pub fn local_storage_overlays_with_scratch(
    function: &PostAllocationMachineFunction,
    selected: Option<&selected_instructions::SelectedFunction>,
    scratch: &mut LocalOverlayScratch,
) -> Vec<u32> {
    let slots = &function.local_storage_slots;
    if slots.len() < 2 || slots.len() >= NO_INDEX as usize {
        return Vec::new();
    }
    let Some(selected) = selected else {
        return Vec::new();
    };
    scratch.order.clear();
    scratch.order.extend(
        slots
            .iter()
            .enumerate()
            .filter_map(|(local_slot_index, slot)| {
                matches!(
                    slot.id,
                    LocalStorageSlotId::Spill { .. }
                        | LocalStorageSlotId::WideScratch { .. }
                        | LocalStorageSlotId::WideScalar { .. }
                        | LocalStorageSlotId::Structural { .. }
                        | LocalStorageSlotId::StructuralCallArgument { .. }
                        | LocalStorageSlotId::Inlined { .. }
                )
                .then_some((slot.id, local_slot_index))
            }),
    );
    if scratch.order.len() < 2 {
        return Vec::new();
    }
    if selected.blocks.len() != function.blocks.len() || function.blocks.len() >= NO_INDEX as usize
    {
        return Vec::new();
    }
    let block_count = function.blocks.len();
    scratch.pred_counts.clear();
    scratch.pred_counts.resize(block_count, 0u32);
    scratch.offsets.clear();
    scratch.offsets.reserve(block_count + 1);
    scratch.offsets.push(0u32);
    for (block_index, (block, physical)) in selected.blocks.iter().zip(&function.blocks).enumerate()
    {
        if block.id != physical.block
            || block.id.0 as usize != block_index
            || physical.instructions.is_empty()
        {
            return Vec::new();
        }
        let Some(inst_count) = u32::try_from(physical.instructions.len()).ok() else {
            return Vec::new();
        };
        let Some(next_offset) = scratch.offsets[block_index].checked_add(inst_count) else {
            return Vec::new();
        };
        if next_offset == NO_INDEX {
            return Vec::new();
        }
        scratch.offsets.push(next_offset);
        for edge in selected_instructions::terminator_successors(&block.terminator) {
            let target_slot = edge.block.0 as usize;
            if target_slot >= block_count {
                return Vec::new();
            }
            let Some(next_count) = scratch.pred_counts[target_slot].checked_add(1) else {
                return Vec::new();
            };
            scratch.pred_counts[target_slot] = next_count;
        }
    }
    scratch.pred_offsets.clear();
    scratch.pred_offsets.reserve(block_count + 1);
    let mut total_preds = 0u32;
    scratch.pred_offsets.push(0);
    for &count in &scratch.pred_counts {
        let Some(next_total) = total_preds.checked_add(count) else {
            return Vec::new();
        };
        total_preds = next_total;
        scratch.pred_offsets.push(total_preds);
    }
    scratch.pred_blocks.clear();
    scratch.pred_blocks.resize(total_preds as usize, 0u32);
    scratch
        .pred_counts
        .copy_from_slice(&scratch.pred_offsets[..block_count]);
    for (block_index, block) in selected.blocks.iter().enumerate() {
        for edge in selected_instructions::terminator_successors(&block.terminator) {
            let target = edge.block.0 as usize;
            let cursor = scratch.pred_counts[target];
            scratch.pred_blocks[cursor as usize] = block_index as u32;
            scratch.pred_counts[target] = cursor + 1;
        }
    }
    let Some(entry) = selected.block_index(selected.entry_block) else {
        return Vec::new();
    };
    if !scratch.order.is_sorted() {
        scratch.order.sort_unstable();
    }
    if scratch.spans.len() < slots.len() {
        scratch.spans.resize_with(slots.len(), Lifetime::default);
    }
    for span in &mut scratch.spans[..slots.len()] {
        span.accesses.clear();
        span.occupied.clear();
        span.pinned = false;
    }
    let order = &scratch.order;
    let spans = &mut scratch.spans[..slots.len()];
    let offsets = &scratch.offsets;
    let mut pin_slot = |slot_id: LocalStorageSlotId| {
        if let Ok(order_entry_index) = order.binary_search_by_key(&slot_id, |row| row.0) {
            spans[order[order_entry_index].1].pinned = true;
        }
    };
    // Pin homes referenced by edge transports outside the instruction roster.
    for block in &selected.blocks {
        for edge in selected_instructions::terminator_successors(&block.terminator) {
            for binding in &edge.structural_bindings {
                match binding.transport {
                    selected_instructions::SelectedStructuralTransport::Address {
                        base,
                        destination,
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        base,
                        destination,
                        ..
                    } => {
                        pin_slot(destination);
                        if let selected_instructions::SelectedAddressBase::Local(source_slot) = base
                        {
                            pin_slot(source_slot);
                        }
                    }
                    selected_instructions::SelectedStructuralTransport::WholeValue {
                        destination,
                        ..
                    } => {
                        pin_slot(destination);
                    }
                    selected_instructions::SelectedStructuralTransport::Unused => {}
                }
            }
            if let Some(case) = &edge.structural_case
                && let selected_instructions::SelectedCaseDispatchSource::Local { slot } =
                    case.source
            {
                pin_slot(slot);
            }
        }
    }
    // Pin structural result homes written by normalized foreign calls.
    for record in &selected.normalized_foreign_calls {
        if let Some(home) = record.call.result.structural_home()
            && let Some(operation) = record.invocation_site.operation()
        {
            pin_slot(LocalStorageSlotId::Structural {
                operation,
                place: home.place(),
            });
        }
    }
    use selected_instructions::{FrameSlotAccessKind as Kind, InstructionSlotRef};
    for (block, (body, selected_block)) in function.blocks.iter().zip(&selected.blocks).enumerate()
    {
        if body.instructions.len() != selected_block.instructions.len() + 1 {
            return Vec::new();
        }
        let instructions = selected_block.instructions.iter().chain(std::iter::once(
            selected_instructions::terminator_instruction(&selected_block.terminator),
        ));
        for (point, (inst, selected_inst)) in body.instructions.iter().zip(instructions).enumerate()
        {
            if inst.instruction != selected_inst.id {
                return Vec::new();
            }
            let (slot, offset, width, write) = match selected_inst.kind.slot_ref() {
                None => continue,
                Some(InstructionSlotRef::DedicatedLocal { slot, .. }) => (slot, 0, 0, false),
                Some(InstructionSlotRef::Frame(access)) => {
                    let Local(slot) = access.slot else {
                        if access.slot == selected_instructions::FrameStorageSlotId::ActivationBase
                        {
                            return Vec::new();
                        }
                        continue;
                    };
                    match access.access {
                        Kind::Load { byte_width } => (slot, access.byte_offset, byte_width, false),
                        Kind::Store { byte_width } => (slot, access.byte_offset, byte_width, true),
                        Kind::Address => {
                            if let Ok(order_entry_index) =
                                order.binary_search_by_key(&slot, |row| row.0)
                            {
                                let local_slot_index = order[order_entry_index].1;
                                if !spans[local_slot_index].pinned
                                    && let Some(accesses) = address_uses::confined_accesses(
                                        function,
                                        selected,
                                        block,
                                        point,
                                        slot,
                                        access.byte_offset,
                                        slots[local_slot_index].byte_size,
                                    )
                                {
                                    let last_origin_use = accesses
                                        .iter()
                                        .filter(|access| access.block == block as u32)
                                        .map(|access| access.point)
                                        .max()
                                        .unwrap_or(point as u32);
                                    spans[local_slot_index].occupied.push((
                                        offsets[block] + point as u32,
                                        offsets[block] + last_origin_use,
                                    ));
                                    for confined in &accesses {
                                        if confined.block != block as u32 {
                                            let global_point =
                                                offsets[confined.block as usize] + confined.point;
                                            spans[local_slot_index]
                                                .occupied
                                                .push((global_point, global_point));
                                        }
                                    }
                                    spans[local_slot_index].accesses.extend(accesses);
                                    continue;
                                }
                            }
                            (slot, 0, 0, false)
                        }
                    }
                }
            };
            let Ok(order_entry_index) = order.binary_search_by_key(&slot, |row| row.0) else {
                continue;
            };
            let local_slot_index = order[order_entry_index].1;
            if let Some(end) = offset.checked_add(u32::from(width))
                && width != 0
                && end <= slots[local_slot_index].byte_size
            {
                spans[local_slot_index].accesses.push(Access {
                    block: block as u32,
                    point: point as u32,
                    start: offset,
                    end,
                    write,
                });
            } else {
                spans[local_slot_index].pinned = true;
            }
        }
    }
    let predecessors = PredecessorCsr {
        offsets: &scratch.pred_offsets,
        blocks: &scratch.pred_blocks,
    };
    for span in spans.iter_mut() {
        span.solve(&predecessors, offsets, entry, &mut scratch.solve_scratch);
    }
    color_with_scratch(
        slots,
        &scratch.spans[..slots.len()],
        &mut scratch.candidates,
        &mut scratch.group_homes,
        &mut scratch.group_tails,
        &mut scratch.group_next_slot,
        &mut scratch.homes,
    )
}

#[cfg(test)]
fn color(slots: &[SelectedLocalStorageSlot], spans: &[Lifetime]) -> Vec<u32> {
    let mut scratch = LocalOverlayScratch::default();
    color_with_scratch(
        slots,
        spans,
        &mut scratch.candidates,
        &mut scratch.group_homes,
        &mut scratch.group_tails,
        &mut scratch.group_next_slot,
        &mut scratch.homes,
    )
}

/// Equal-geometry homes are interchangeable. In start order a new home
/// is necessary exactly when every existing home is still live. Thus the
/// number of homes equals peak occupancy, even for adversarial slot IDs.
fn color_intervals(
    candidates: &mut [u32],
    spans: &[Lifetime],
    homes: &mut std::collections::BinaryHeap<std::cmp::Reverse<(u32, u32)>>,
) -> Vec<u32> {
    use std::cmp::Reverse;

    let start_key = |&index: &u32| (spans[index as usize].occupied[0].0, index);
    if !candidates.is_sorted_by_key(start_key) {
        candidates.sort_unstable_by_key(start_key);
    }
    homes.clear();
    let mut backing = Vec::new();
    for &index in candidates.iter() {
        let (start, end) = spans[index as usize].occupied[0];
        // Both endpoints are occupied, including the instruction of a dead store.
        if let Some(mut earliest) = homes.peek_mut() {
            let Reverse((last_use, home)) = *earliest;
            if last_use < start {
                if backing.is_empty() {
                    backing.resize(spans.len(), NO_LOCAL_OVERLAY);
                }
                backing[index as usize] = home;
                *earliest = Reverse((end, home));
                continue;
            }
        }
        homes.push(Reverse((end, index)));
    }
    backing
}

fn color_with_scratch(
    slots: &[SelectedLocalStorageSlot],
    spans: &[Lifetime],
    candidates: &mut Vec<u32>,
    group_homes: &mut Vec<u32>,
    group_tails: &mut Vec<u32>,
    group_next_slot: &mut Vec<u32>,
    homes: &mut std::collections::BinaryHeap<std::cmp::Reverse<(u32, u32)>>,
) -> Vec<u32> {
    if slots.len() >= NO_INDEX as usize {
        return Vec::new();
    }
    candidates.clear();
    candidates.extend(
        (0..slots.len())
            .filter(|&slot_index| {
                !spans[slot_index].pinned && !spans[slot_index].occupied.is_empty()
            })
            .map(|slot_index| slot_index as u32),
    );
    if candidates.len() < 2 {
        return Vec::new();
    }
    // Include private slots in the geometry check so changing the order
    // of physical homes cannot introduce padding around a different slot.
    if slots
        .iter()
        .all(|slot| slot.byte_size == slots[0].byte_size && slot.alignment == slots[0].alignment)
        && candidates
            .iter()
            .all(|&index| spans[index as usize].occupied.len() == 1)
    {
        return color_intervals(candidates, spans, homes);
    }
    let candidate_key = |&slot_index: &u32| {
        let slot = &slots[slot_index as usize];
        (
            std::cmp::Reverse(slot.byte_size),
            std::cmp::Reverse(slot.alignment),
            slot_index,
        )
    };
    if !candidates.is_sorted_by_key(candidate_key) {
        candidates.sort_unstable_by_key(candidate_key);
    }
    let mut backing: Vec<u32> = Vec::new();
    group_homes.clear();
    group_tails.clear();
    group_next_slot.clear();
    group_next_slot.resize(slots.len(), NO_INDEX);
    for &candidate_slot_index in candidates.iter() {
        let candidate = candidate_slot_index as usize;
        let span = &spans[candidate];
        let matched_group = group_homes
            .iter()
            .enumerate()
            .find_map(|(group_index, &home_slot)| {
                let home = &slots[home_slot as usize];
                if home.byte_size < slots[candidate].byte_size
                    || home.alignment < slots[candidate].alignment
                {
                    return None;
                }
                let mut member_slot = home_slot;
                while member_slot != NO_INDEX {
                    if !span.disjoint(&spans[member_slot as usize]) {
                        return None;
                    }
                    member_slot = group_next_slot[member_slot as usize];
                }
                Some((group_index, home_slot))
            });
        if let Some((group_index, home_slot)) = matched_group {
            if backing.is_empty() {
                backing.resize(slots.len(), NO_LOCAL_OVERLAY);
            }
            backing[candidate] = home_slot;
            let prev_tail = group_tails[group_index] as usize;
            group_next_slot[prev_tail] = candidate_slot_index;
            group_tails[group_index] = candidate_slot_index;
        } else {
            group_homes.push(candidate_slot_index);
            group_tails.push(candidate_slot_index);
        }
    }
    backing
}

#[cfg(test)]
mod tests {
    use super::{Access, Lifetime, LifetimeSolveScratch, NO_LOCAL_OVERLAY, PredecessorCsr};

    fn span(accesses: &[(u32, u32, u32, u32, bool)], predecessors: &[Vec<u32>]) -> Lifetime {
        let mut life = Lifetime::default();
        for &(block, point, start, end, write) in accesses {
            life.accesses.push(Access {
                block,
                point,
                start,
                end,
                write,
            });
        }
        let mut pred_offsets = Vec::with_capacity(predecessors.len() + 1);
        let mut pred_blocks = Vec::new();
        pred_offsets.push(0u32);
        for row in predecessors {
            pred_blocks.extend_from_slice(row);
            pred_offsets.push(pred_blocks.len() as u32);
        }
        let csr = PredecessorCsr {
            offsets: &pred_offsets,
            blocks: &pred_blocks,
        };
        let offsets: Vec<_> = (0..=predecessors.len()).map(|b| (b * 8) as u32).collect();
        let mut solve_scratch = LifetimeSolveScratch::default();
        life.solve(&csr, &offsets, 0, &mut solve_scratch);
        life
    }

    #[test]
    fn exclusive_arms_and_dead_writes() {
        let cfg = [vec![], vec![0], vec![0]];
        let a = span(&[(1, 0, 0, 8, true), (1, 5, 0, 8, false)], &cfg);
        let b = span(&[(2, 0, 0, 8, true), (2, 5, 0, 8, false)], &cfg);
        let clobber = span(&[(1, 3, 0, 8, true)], &cfg);
        assert!(!a.pinned && !b.pinned);
        assert!(a.disjoint(&b));
        assert!(!a.disjoint(&clobber));
    }

    #[test]
    fn loop_carried_partial_value_survives_intervening_stores() {
        let cfg = [vec![], vec![0, 2], vec![1]];
        let a = span(
            &[(0, 2, 0, 8, true), (1, 1, 0, 4, true), (1, 3, 0, 8, false)],
            &cfg,
        );
        let b = span(&[(2, 4, 0, 8, true)], &cfg);
        assert!(!a.pinned);
        assert!(!a.disjoint(&b));
    }

    fn uniform_slots(count: u32) -> Vec<selected_instructions::SelectedLocalStorageSlot> {
        use selected_instructions::{
            LocalStorageSlotId, SelectedLocalStorageSlot, VirtualRegisterId,
        };

        (0..count)
            .map(|index| SelectedLocalStorageSlot {
                id: LocalStorageSlotId::Spill {
                    register: VirtualRegisterId(index),
                },
                byte_size: 64,
                alignment: 16,
                reason: selected_instructions::StackSlotReason::for_test_slot(
                    LocalStorageSlotId::Spill {
                        register: VirtualRegisterId(index),
                    },
                ),
            })
            .collect()
    }

    #[test]
    fn uniform_storage_respects_pins_and_later_live_ranges() {
        let slots = uniform_slots(3);
        let cfg = [vec![]];
        let mut spans = [
            span(&[(0, 0, 0, 8, true), (0, 5, 0, 8, true)], &cfg),
            span(&[(0, 4, 0, 8, true), (0, 6, 0, 8, false)], &cfg),
            span(&[(0, 2, 0, 8, true)], &cfg),
        ];
        spans[2].pinned = true;
        assert!(super::color(&slots, &spans).is_empty());
        spans[0] = span(&[(0, 0, 0, 8, true)], &cfg);
        assert_eq!(
            super::color(&slots, &spans),
            vec![NO_LOCAL_OVERLAY, 0, NO_LOCAL_OVERLAY]
        );
    }

    #[test]
    fn uniform_intervals_use_exactly_peak_storage() {
        let slots = uniform_slots(4);
        // All 10,000 ordered choices of four closed intervals over four
        // instructions. In particular [1,1], [1,2], [3,3], [2,3] requires
        // only two homes, while first fit in slot order allocated three.
        let intervals: Vec<_> = (0..4u32)
            .flat_map(|start| (start..4u32).map(move |end| (start, end)))
            .collect();
        for mut choice in 0..intervals.len().pow(4) {
            let spans: Vec<_> = slots
                .iter()
                .map(|_| {
                    let range = intervals[choice % intervals.len()];
                    choice /= intervals.len();
                    Lifetime {
                        occupied: vec![range],
                        ..Default::default()
                    }
                })
                .collect();
            let peak = (0..4u32)
                .map(|point| {
                    spans
                        .iter()
                        .filter(|span| {
                            let (start, end) = span.occupied[0];
                            start <= point && point <= end
                        })
                        .count()
                })
                .max()
                .unwrap();
            let backing = super::color(&slots, &spans);
            let home = |index: usize| {
                backing
                    .get(index)
                    .copied()
                    .filter(|&owner| owner != NO_LOCAL_OVERLAY)
                    .map_or(index, |owner| owner as usize)
            };
            let shared_count = backing
                .iter()
                .filter(|&&owner| owner != NO_LOCAL_OVERLAY)
                .count();
            assert_eq!(slots.len() - shared_count, peak);
            for index in 0..slots.len() {
                assert!(home(index) < slots.len());
                assert_eq!(home(home(index)), home(index));
                for other in 0..index {
                    assert!(home(index) != home(other) || spans[index].disjoint(&spans[other]));
                }
            }
        }
    }

    #[test]
    fn shared_storage_checks_all_members_geometry_and_pinned_homes() {
        use selected_instructions::{
            LocalStorageSlotId, SelectedLocalStorageSlot, VirtualRegisterId,
        };
        let slots: Vec<_> = [(384, 16), (16, 8), (32, 8), (512, 16), (8, 32), (8, 8)]
            .into_iter()
            .enumerate()
            .map(|(i, (byte_size, alignment))| SelectedLocalStorageSlot {
                id: LocalStorageSlotId::Spill {
                    register: VirtualRegisterId(i as u32),
                },
                byte_size,
                alignment,
                reason: selected_instructions::StackSlotReason::for_test_slot(
                    LocalStorageSlotId::Spill {
                        register: VirtualRegisterId(i as u32),
                    },
                ),
            })
            .collect();
        let mut lives: Vec<_> = [(0, 1), (3, 5), (4, 6), (7, 8), (9, 10), (11, 12)]
            .into_iter()
            .map(|range| Lifetime {
                occupied: vec![range],
                ..Default::default()
            })
            .collect();
        lives[5].pinned = true;
        assert_eq!(
            super::color(&slots, &lives),
            vec![
                3,
                NO_LOCAL_OVERLAY,
                3,
                NO_LOCAL_OVERLAY,
                NO_LOCAL_OVERLAY,
                NO_LOCAL_OVERLAY
            ]
        );
    }

    #[test]
    fn read_of_unestablished_bytes_pins_home() {
        let cfg = [vec![]];
        let a = span(&[(0, 1, 0, 4, true), (0, 2, 0, 8, false)], &cfg);
        assert!(a.pinned);
    }

    #[test]
    fn twenty_four_block_loop_and_twenty_four_slot_coloring_parity() {
        // 24-block chain 0 -> 1 -> ... -> 23 with backedge 23 -> 1 (exceeds legacy 16-block cap).
        let mut cfg: Vec<Vec<u32>> = vec![Vec::new(); 24];
        for b in 1..24u32 {
            cfg[b as usize].push(b - 1);
        }
        cfg[1].push(23);
        let a = span(
            &[(0, 2, 0, 8, true), (1, 1, 0, 4, true), (23, 3, 0, 8, false)],
            &cfg,
        );
        let mid_clobber = span(&[(12, 4, 0, 8, true)], &cfg);
        assert!(!a.pinned);
        assert!(!a.disjoint(&mid_clobber));

        // 24 uniform single-interval slots forming 3 parallel chains of 8 disjoint intervals:
        // peak occupancy = 3 -> exactly 3 physical homes (21 overlaid slots).
        let slots = uniform_slots(24);
        let lives: Vec<_> = (0..24u32)
            .map(|i| {
                let stage = i / 3;
                let start = stage * 10;
                let end = start + 5;
                Lifetime {
                    occupied: vec![(start, end)],
                    ..Default::default()
                }
            })
            .collect();
        let backing = super::color(&slots, &lives);
        assert_eq!(backing.len(), 24);
        let shared = backing.iter().filter(|&&b| b != NO_LOCAL_OVERLAY).count();
        assert_eq!(shared, 21);
        assert_eq!(backing[0], NO_LOCAL_OVERLAY);
        assert_eq!(backing[1], NO_LOCAL_OVERLAY);
        assert_eq!(backing[2], NO_LOCAL_OVERLAY);
        for &owner in &backing[3..24] {
            assert!(owner < 3);
        }
    }

    #[test]
    fn block_local_fast_path_matches_cfg_liveness_and_avoids_block_scratch() {
        // 24-block chain with all accesses write-before-read inside their own blocks:
        // must solve with zero per-block scratch or boundary vector allocations.
        let mut pred_offsets = Vec::with_capacity(25);
        let mut pred_blocks = Vec::new();
        pred_offsets.push(0u32);
        for b in 0..24u32 {
            if b > 0 {
                pred_blocks.push(b - 1);
            }
            pred_offsets.push(pred_blocks.len() as u32);
        }
        let csr = PredecessorCsr {
            offsets: &pred_offsets,
            blocks: &pred_blocks,
        };
        let offsets: Vec<u32> = (0..=24).map(|b| (b * 10) as u32).collect();
        let mut scratch = LifetimeSolveScratch::default();

        let mut life = Lifetime::default();
        // Block 3: dead store at 1, then store at 4..read at 7
        // Block 19: store at 2, read at 5, read at 8 (adjacent write at 2..8)
        for &(block, point, write) in &[
            (19u32, 8u32, false),
            (3, 4, true),
            (3, 1, true),
            (19, 2, true),
            (3, 7, false),
            (19, 5, false),
        ] {
            life.accesses.push(Access {
                block,
                point,
                start: 0,
                end: 8,
                write,
            });
        }
        life.solve(&csr, &offsets, 0, &mut scratch);
        assert!(!life.pinned);
        assert_eq!(life.occupied, vec![(31, 31), (34, 37), (192, 198)]);
        assert!(scratch.boundaries.is_empty());
        assert!(scratch.block_state.is_empty());
        assert!(scratch.block_end.is_empty());
        assert!(scratch.pending.is_empty());

        // Partial-byte cross-block read on [4..8) while [0..4) stays block-local
        // must fall back to CFG liveness and allocate scratch lazily.
        let mut mixed = Lifetime::default();
        for &(block, point, start, end, write) in &[
            (1u32, 2u32, 0u32, 8u32, true),
            (5, 1, 0, 4, true),
            (5, 3, 0, 8, false),
        ] {
            mixed.accesses.push(Access {
                block,
                point,
                start,
                end,
                write,
            });
        }
        mixed.solve(&csr, &offsets, 0, &mut scratch);
        assert!(!mixed.pinned);
        assert_eq!(mixed.occupied, vec![(12, 53)]);
        assert!(!scratch.block_state.is_empty());
    }

    #[test]
    fn same_point_read_and_write_preserves_backward_liveness() {
        // Block 0 writes at point 1; block 1 both writes and reads at the same
        // instruction point 2 (with the write pushed first), then reads at 5.
        // Backward liveness from the read at (1, 2) must stay live back to (0, 1).
        let cfg = [vec![], vec![0]];
        let a = span(
            &[
                (0, 1, 0, 8, true),
                (1, 2, 0, 8, true),
                (1, 2, 0, 8, false),
                (1, 5, 0, 8, false),
            ],
            &cfg,
        );
        let intervening = span(&[(0, 5, 0, 8, true)], &cfg);
        assert!(!a.pinned);
        assert_eq!(a.occupied, vec![(1, 13)]);
        assert!(!a.disjoint(&intervening));
    }
}
