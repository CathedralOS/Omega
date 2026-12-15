//! Backward byte-range liveness for directly accessed physical frame homes.
use post_allocation_machine::PostAllocationMachineFunction;
use selected_instructions::{
    FrameStorageSlotId::Local, LocalStorageSlotId, SelectedLocalStorageSlot,
};

#[derive(Clone, Copy)]
struct Access {
    block: usize,
    point: usize,
    start: u32,
    end: u32,
    write: bool,
}

#[derive(Default)]
struct Lifetime {
    accesses: Vec<Access>,
    // Inclusive instruction ranges in block order. A store occupies its
    // instruction even if nobody reads the value.
    occupied: Vec<(usize, usize)>,
    pinned: bool,
}

#[derive(Default)]
struct LifetimeSolveScratch {
    boundaries: Vec<u32>,
    first_write: Vec<Option<bool>>,
    live_in: Vec<bool>,
    live_out: Vec<bool>,
    pending: Vec<usize>,
    block_end: Vec<Option<usize>>,
    merged: Vec<(usize, usize)>,
}

impl LifetimeSolveScratch {
    fn for_blocks(block_count: usize) -> Self {
        Self {
            boundaries: Vec::new(),
            first_write: vec![None; block_count],
            live_in: vec![false; block_count],
            live_out: vec![false; block_count],
            pending: Vec::new(),
            block_end: vec![None; block_count],
            merged: Vec::new(),
        }
    }

    fn reset_for_segment(&mut self, block_count: usize) {
        self.first_write.resize(block_count, None);
        self.first_write.fill(None);
        self.live_in.resize(block_count, false);
        self.live_in.fill(false);
        self.live_out.resize(block_count, false);
        self.live_out.fill(false);
        self.pending.clear();
        self.block_end.resize(block_count, None);
    }
}

struct PredecessorCsr {
    offsets: Vec<usize>,
    blocks: Vec<usize>,
}

impl PredecessorCsr {
    fn block_count(&self) -> usize {
        self.offsets.len().saturating_sub(1)
    }

    fn predecessors_of(&self, block_index: usize) -> &[usize] {
        &self.blocks[self.offsets[block_index]..self.offsets[block_index + 1]]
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
        predecessors: &PredecessorCsr,
        offsets: &[usize],
        entry: usize,
        scratch: &mut LifetimeSolveScratch,
    ) {
        if self.pinned || self.accesses.is_empty() {
            return;
        }
        if !self
            .accesses
            .is_sorted_by_key(|access| (access.block, access.point))
        {
            self.accesses
                .sort_by_key(|access| (access.block, access.point));
        }
        // Split at access boundaries. All bytes in one segment have the same
        // transfer function, including partially overlapping loads and stores.
        scratch.boundaries.clear();
        let first_start = self.accesses[0].start;
        let first_end = self.accesses[0].end;
        if self.accesses[1..]
            .iter()
            .all(|access| access.start == first_start && access.end == first_end)
        {
            if first_start < first_end {
                scratch.boundaries.push(first_start);
                scratch.boundaries.push(first_end);
            } else {
                scratch.boundaries.push(first_start);
            }
        } else {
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
        }
        let block_count = predecessors.block_count();
        // Bound compile-time scratch and work for unusually fragmented homes.
        // Retaining their original private storage preserves all semantics.
        if scratch
            .boundaries
            .len()
            .saturating_mul(self.accesses.len() + block_count)
            > 1_000_000
        {
            self.pinned = true;
            return;
        }
        let segment_count = scratch.boundaries.len().saturating_sub(1);
        for segment_index in 0..segment_count {
            let byte = scratch.boundaries[segment_index];
            scratch.reset_for_segment(block_count);
            for access in self
                .accesses
                .iter()
                .filter(|access| access.start <= byte && byte < access.end)
            {
                if scratch.first_write[access.block].is_none() {
                    scratch.first_write[access.block] = Some(access.write);
                    if !access.write {
                        scratch.live_in[access.block] = true;
                        scratch.pending.push(access.block);
                    }
                }
            }
            while let Some(block_index) = scratch.pending.pop() {
                for &predecessor_index in predecessors.predecessors_of(block_index) {
                    scratch.live_out[predecessor_index] = true;
                    if !scratch.live_in[predecessor_index]
                        && scratch.first_write[predecessor_index].is_none()
                    {
                        scratch.live_in[predecessor_index] = true;
                        scratch.pending.push(predecessor_index);
                    }
                }
            }
            if scratch.live_in[entry] {
                // Incoming bytes may have been established by the ABI.
                self.pinned = true;
                return;
            }
            for block_index in 0..block_count {
                scratch.block_end[block_index] =
                    scratch.live_out[block_index].then(|| offsets[block_index + 1] - 1);
            }
            for access in self
                .accesses
                .iter()
                .rev()
                .filter(|access| access.start <= byte && byte < access.end)
            {
                let point = offsets[access.block] + access.point;
                if access.write {
                    self.occupied.push((
                        point,
                        scratch.block_end[access.block].take().unwrap_or(point),
                    ));
                } else {
                    scratch.block_end[access.block].get_or_insert(point);
                }
            }
            for (block_index, end_point) in scratch.block_end.iter().copied().enumerate() {
                if let Some(end_point) = end_point {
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
        .filter_map(|(local_slot_index, slot)| {
            (matches!(
                slot.id,
                LocalStorageSlotId::Spill { .. }
                    | LocalStorageSlotId::WideScratch { .. }
                    | LocalStorageSlotId::WideScalar { .. }
            ) || (direct_structurals && matches!(slot.id, LocalStorageSlotId::Structural { .. })))
            .then_some((slot.id, local_slot_index))
        })
        .collect();
    if order.len() < 2 {
        return Vec::new();
    }
    if selected.blocks.len() != function.blocks.len() {
        return Vec::new();
    }
    let block_count = function.blocks.len();
    let mut pred_counts = vec![0usize; block_count];
    let mut raw_edges: Vec<(usize, usize)> = Vec::new();
    let mut offsets = Vec::with_capacity(block_count + 1);
    offsets.push(0);
    for (block_index, (block, physical)) in selected.blocks.iter().zip(&function.blocks).enumerate()
    {
        if block.id != physical.block
            || block.id.0 as usize != block_index
            || physical.instructions.is_empty()
        {
            return Vec::new();
        }
        offsets.push(offsets[block_index] + physical.instructions.len());
        for edge in selected_instructions::terminator_successors(&block.terminator) {
            let target_slot = edge.block.0 as usize;
            if target_slot >= block_count {
                return Vec::new();
            }
            pred_counts[target_slot] += 1;
            raw_edges.push((block_index, target_slot));
        }
    }
    let mut pred_offsets = Vec::with_capacity(block_count + 1);
    let mut total_preds = 0usize;
    pred_offsets.push(0);
    for &count in &pred_counts {
        total_preds += count;
        pred_offsets.push(total_preds);
    }
    let mut pred_blocks = vec![0usize; total_preds];
    pred_counts.copy_from_slice(&pred_offsets[..block_count]);
    for (source_block, target_block) in raw_edges {
        let cursor = pred_counts[target_block];
        pred_blocks[cursor] = source_block;
        pred_counts[target_block] = cursor + 1;
    }
    let predecessors = PredecessorCsr {
        offsets: pred_offsets,
        blocks: pred_blocks,
    };
    let Some(entry) = selected.block_index(selected.entry_block) else {
        return Vec::new();
    };
    if !order.is_sorted() {
        order.sort_unstable();
    }
    let mut spans: Vec<_> = slots.iter().map(|_| Lifetime::default()).collect();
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
                            if direct_structurals
                                && let Ok(order_entry_index) =
                                    order.binary_search_by_key(&slot, |row| row.0)
                                && let Some(reads) =
                                    address_uses::confined_reads(function, selected, block, point)
                            {
                                let local_slot_index = order[order_entry_index].1;
                                let last_read_point = reads.last().copied().unwrap_or(point);
                                spans[local_slot_index].occupied.push((
                                    offsets[block] + point,
                                    offsets[block] + last_read_point,
                                ));
                                for read in reads {
                                    spans[local_slot_index].accesses.push(Access {
                                        block,
                                        point: read,
                                        start: 0,
                                        end: slots[local_slot_index].byte_size,
                                        write: false,
                                    });
                                }
                                continue;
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
                    block,
                    point,
                    start: offset,
                    end,
                    write,
                });
            } else {
                spans[local_slot_index].pinned = true;
            }
        }
    }
    let mut solve_scratch = LifetimeSolveScratch::for_blocks(predecessors.block_count());
    for span in &mut spans {
        span.solve(&predecessors, &offsets, entry, &mut solve_scratch);
    }
    color(slots, &spans)
}

/// Equal-geometry homes are interchangeable. In start order a new home
/// is necessary exactly when every existing home is still live. Thus the
/// number of homes equals peak occupancy, even for adversarial slot IDs.
fn color_intervals(mut candidates: Vec<usize>, spans: &[Lifetime]) -> Vec<Option<usize>> {
    use std::cmp::Reverse;
    use std::collections::BinaryHeap;

    let start_key = |&index: &usize| (spans[index].occupied[0].0, index);
    if !candidates.is_sorted_by_key(start_key) {
        candidates.sort_unstable_by_key(start_key);
    }
    let mut homes = BinaryHeap::<Reverse<(usize, usize)>>::new();
    let mut backing = Vec::new();
    for index in candidates {
        let (start, end) = spans[index].occupied[0];
        // Both endpoints are occupied, including the instruction of a dead store.
        if let Some(mut earliest) = homes.peek_mut() {
            let Reverse((last_use, home)) = *earliest;
            if last_use < start {
                if backing.is_empty() {
                    backing.resize(spans.len(), None);
                }
                backing[index] = Some(home);
                *earliest = Reverse((end, home));
                continue;
            }
        }
        homes.push(Reverse((end, index)));
    }
    backing
}

fn color(slots: &[SelectedLocalStorageSlot], spans: &[Lifetime]) -> Vec<Option<usize>> {
    let mut candidates: Vec<_> = (0..slots.len())
        .filter(|&slot_index| !spans[slot_index].pinned && !spans[slot_index].occupied.is_empty())
        .collect();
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
            .all(|&index| spans[index].occupied.len() == 1)
    {
        return color_intervals(candidates, spans);
    }
    let candidate_key = |&slot_index: &usize| {
        (
            std::cmp::Reverse(slots[slot_index].byte_size),
            std::cmp::Reverse(slots[slot_index].alignment),
            slot_index,
        )
    };
    if !candidates.is_sorted_by_key(candidate_key) {
        candidates.sort_unstable_by_key(candidate_key);
    }
    let mut backing: Vec<Option<usize>> = Vec::new();
    let mut group_homes: Vec<usize> = Vec::with_capacity(candidates.len());
    let mut group_tails: Vec<usize> = Vec::with_capacity(candidates.len());
    let mut group_next_slot: Vec<usize> = vec![usize::MAX; slots.len()];
    for candidate_slot_index in candidates {
        let span = &spans[candidate_slot_index];
        let matched_group = group_homes
            .iter()
            .enumerate()
            .find_map(|(group_index, &home_slot)| {
                let home = &slots[home_slot];
                if home.byte_size < slots[candidate_slot_index].byte_size
                    || home.alignment < slots[candidate_slot_index].alignment
                {
                    return None;
                }
                let mut member_slot = home_slot;
                while member_slot != usize::MAX {
                    if !span.disjoint(&spans[member_slot]) {
                        return None;
                    }
                    member_slot = group_next_slot[member_slot];
                }
                Some((group_index, home_slot))
            });
        if let Some((group_index, home_slot)) = matched_group {
            if backing.is_empty() {
                backing.resize(slots.len(), None);
            }
            backing[candidate_slot_index] = Some(home_slot);
            let prev_tail = group_tails[group_index];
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
    use super::{Access, Lifetime, LifetimeSolveScratch, PredecessorCsr};

    fn span(accesses: &[(usize, usize, u32, u32, bool)], predecessors: &[Vec<usize>]) -> Lifetime {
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
        pred_offsets.push(0);
        for row in predecessors {
            pred_blocks.extend_from_slice(row);
            pred_offsets.push(pred_blocks.len());
        }
        let csr = PredecessorCsr {
            offsets: pred_offsets,
            blocks: pred_blocks,
        };
        let offsets: Vec<_> = (0..=predecessors.len()).map(|b| b * 8).collect();
        let mut solve_scratch = LifetimeSolveScratch::for_blocks(predecessors.len());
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
        assert_eq!(super::color(&slots, &spans), vec![None, Some(0), None]);
    }

    #[test]
    fn uniform_intervals_use_exactly_peak_storage() {
        let slots = uniform_slots(4);
        // All 10,000 ordered choices of four closed intervals over four
        // instructions. In particular [1,1], [1,2], [3,3], [2,3] requires
        // only two homes, while first fit in slot order allocated three.
        let intervals: Vec<_> = (0..4)
            .flat_map(|start| (start..4).map(move |end| (start, end)))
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
            let peak = (0..4)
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
            let home = |index: usize| backing.get(index).copied().flatten().unwrap_or(index);
            assert_eq!(slots.len() - backing.iter().flatten().count(), peak);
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
            vec![Some(3), None, Some(3), None, None, None]
        );
    }

    #[test]
    fn read_of_unestablished_bytes_pins_home() {
        let cfg = [vec![]];
        let a = span(&[(0, 1, 0, 4, true), (0, 2, 0, 8, false)], &cfg);
        assert!(a.pinned);
    }
}
