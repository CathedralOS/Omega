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

#[derive(Clone, Copy, Default)]
struct BlockInfo {
    insn_offset: u32,
    pred_offset: u32,
    pred_cursor: u32,
    // Packed per-block state bits: BLOCK_FIRST_READ | BLOCK_FIRST_WRITE | BLOCK_LIVE_IN | BLOCK_LIVE_OUT.
    state: u8,
    end: u32,
}

#[derive(Clone, Copy)]
struct Lifetime {
    // Inclusive instruction ranges in `LocalOverlayScratch::occupied_pool`.
    occupied_start: u32,
    occupied_len: u32,
    // Intrusive singly-linked list of slots overlaid onto the same backing home.
    next_group_slot: u32,
    pinned: bool, // When true, this home cannot be overlaid and keeps private storage.
}

impl Default for Lifetime {
    fn default() -> Self {
        Self {
            occupied_start: 0,
            occupied_len: 0,
            next_group_slot: NO_INDEX,
            pinned: false,
        }
    }
}

impl Lifetime {
    #[inline]
    fn occupied<'a>(&self, pool: &'a [(u32, u32)]) -> &'a [(u32, u32)] {
        let start = self.occupied_start as usize;
        &pool[start..start + self.occupied_len as usize]
    }
}

#[derive(Default)]
struct LifetimeSolveScratch {
    boundaries: Vec<u32>,
    pending: Vec<u32>,
}

/// Caller-owned reusable buffers for `local_storage_overlays_with_scratch`.
#[derive(Default)]
pub struct LocalOverlayScratch {
    order: Vec<(LocalStorageSlotId, usize)>,
    blocks: Vec<BlockInfo>,
    pred_blocks: Vec<u32>,
    accesses: Vec<(u32, Access)>,
    occupied_pool: Vec<(u32, u32)>,
    spans: Vec<Lifetime>,
    solve_scratch: LifetimeSolveScratch,
    instruction_index: address_uses::InstructionIndex,
    groups: Vec<(u32, u32)>, // `(home_slot, tail_slot)` for each overlay group.
    homes: std::collections::BinaryHeap<std::cmp::Reverse<(u32, u32)>>,
}

impl LocalOverlayScratch {
    // The budget limits retained storage between functions, never the
    // number of blocks, slots or accesses accepted during a solve.
    fn reset(&mut self) {
        fn bytes<T>(buffer: &Vec<T>) -> usize {
            buffer.capacity() * std::mem::size_of::<T>()
        }
        let retained = bytes(&self.order)
            + bytes(&self.blocks)
            + bytes(&self.pred_blocks)
            + bytes(&self.accesses)
            + self.instruction_index.retained_bytes()
            + bytes(&self.occupied_pool)
            + bytes(&self.spans)
            + bytes(&self.solve_scratch.boundaries)
            + bytes(&self.solve_scratch.pending)
            + bytes(&self.groups)
            + self.homes.capacity() * std::mem::size_of::<(u32, u32)>();
        if retained > 256 * 1024 {
            *self = Self::default();
        } else {
            self.order.clear();
            self.blocks.clear();
            self.pred_blocks.clear();
            self.accesses.clear();
            self.occupied_pool.clear();
            self.spans.clear();
            self.solve_scratch.boundaries.clear();
            self.solve_scratch.pending.clear();
            self.groups.clear();
            self.homes.clear();
        }
    }
}

fn disjoint_ranges(left: &[(u32, u32)], right: &[(u32, u32)]) -> bool {
    let mut right_iter = right.iter().peekable();
    for &(start, end) in left {
        while right_iter.peek().is_some_and(|range| range.1 < start) {
            right_iter.next();
        }
        if right_iter.peek().is_some_and(|range| range.0 <= end) {
            return false;
        }
    }
    true
}

fn coalesce_ranges_from(pool: &mut Vec<(u32, u32)>, start: usize) {
    let slice = &mut pool[start..];
    if slice.len() <= 1
        || slice
            .windows(2)
            .all(|pair| pair[1].0 > pair[0].1.saturating_add(1))
    {
        return;
    }
    if !slice.is_sorted() {
        slice.sort_unstable();
    }
    let mut write = 0usize;
    for read in 1..slice.len() {
        let (range_start, range_end) = slice[read];
        if range_start <= slice[write].1.saturating_add(1) {
            slice[write].1 = slice[write].1.max(range_end);
        } else {
            write += 1;
            slice[write] = (range_start, range_end);
        }
    }
    pool.truncate(start + write + 1);
}

/// Solve backward byte-range liveness for one local storage slot whose sorted
/// `accesses` are already ordered by `(block, point, write)`. Appends occupied
/// intervals into `occupied_pool` and returns `true` if the home must stay pinned.
fn solve_slot_accesses(
    accesses: &[(u32, Access)],
    blocks: &mut [BlockInfo],
    pred_blocks: &[u32],
    entry: usize,
    scratch: &mut LifetimeSolveScratch,
    occupied_pool: &mut Vec<(u32, u32)>,
) -> bool {
    if accesses.is_empty() {
        return false;
    }
    // Split at access boundaries. All bytes in one segment have the same
    // transfer function, including partially overlapping loads and stores.
    let first_start = accesses[0].1.start;
    let first_end = accesses[0].1.end;
    let uniform_span = accesses[1..]
        .iter()
        .all(|(_, access)| access.start == first_start && access.end == first_end);
    let boundary_count = if uniform_span {
        if first_start < first_end { 2 } else { 1 }
    } else {
        scratch.boundaries.clear();
        scratch.boundaries.extend(
            accesses
                .iter()
                .flat_map(|(_, access)| [access.start, access.end]),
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
    let block_count = blocks.len().saturating_sub(1);
    // Bound compile-time scratch and work for unusually fragmented homes.
    // Retaining their original private storage preserves all semantics.
    if boundary_count.saturating_mul(accesses.len() + block_count) > 1_000_000 {
        return true;
    }
    let segment_count = boundary_count.saturating_sub(1);
    for segment_index in 0..segment_count {
        let byte = if uniform_span {
            first_start
        } else {
            scratch.boundaries[segment_index]
        };
        // `accesses` is sorted by `(block, point)`, so accesses in each block
        // are contiguous. If every accessed block's first access to `byte` is a
        // write, no block is live-in or live-out and occupied ranges can be
        // emitted in O(|accesses|) without touching per-block CFG state.
        let mut has_block_first_read = false;
        let mut last_block = NO_INDEX;
        for (_, access) in accesses {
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
            for (_, access) in accesses.iter().rev() {
                if !(access.start <= byte && byte < access.end) {
                    continue;
                }
                if access.block != current_block {
                    current_block = access.block;
                    current_end = NO_INDEX;
                }
                let point = blocks[access.block as usize].insn_offset + access.point;
                if access.write {
                    let end_point = std::mem::replace(&mut current_end, NO_INDEX);
                    occupied_pool.push((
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
        for block in &mut blocks[..block_count] {
            block.state = 0;
            block.end = NO_INDEX;
        }
        scratch.pending.clear();
        for (_, access) in accesses
            .iter()
            .filter(|(_, access)| access.start <= byte && byte < access.end)
        {
            let block = access.block as usize;
            if (blocks[block].state & BLOCK_FIRST_SEEN_MASK) == 0 {
                if access.write {
                    blocks[block].state |= BLOCK_FIRST_WRITE;
                } else {
                    blocks[block].state |= BLOCK_FIRST_READ | BLOCK_LIVE_IN;
                    scratch.pending.push(access.block);
                }
            }
        }
        while let Some(block_index) = scratch.pending.pop() {
            let block_slot = block_index as usize;
            let pred_start = blocks[block_slot].pred_offset as usize;
            let pred_end = blocks[block_slot + 1].pred_offset as usize;
            for &predecessor_index in &pred_blocks[pred_start..pred_end] {
                let pred = predecessor_index as usize;
                let state = blocks[pred].state;
                blocks[pred].state = state | BLOCK_LIVE_OUT;
                if (state & (BLOCK_LIVE_IN | BLOCK_FIRST_SEEN_MASK)) == 0 {
                    blocks[pred].state |= BLOCK_LIVE_IN;
                    scratch.pending.push(predecessor_index);
                }
            }
        }
        if (blocks[entry].state & BLOCK_LIVE_IN) != 0 {
            // Incoming bytes may have been established by the ABI.
            return true;
        }
        for block_index in 0..block_count {
            blocks[block_index].end = if (blocks[block_index].state & BLOCK_LIVE_OUT) != 0 {
                blocks[block_index + 1].insn_offset - 1
            } else {
                NO_INDEX
            };
        }
        for (_, access) in accesses
            .iter()
            .rev()
            .filter(|(_, access)| access.start <= byte && byte < access.end)
        {
            let block = access.block as usize;
            let point = blocks[block].insn_offset + access.point;
            if access.write {
                let end_point = std::mem::replace(&mut blocks[block].end, NO_INDEX);
                occupied_pool.push((
                    point,
                    if end_point != NO_INDEX {
                        end_point
                    } else {
                        point
                    },
                ));
            } else if blocks[block].end == NO_INDEX {
                blocks[block].end = point;
            }
        }
        for block in &blocks[..block_count] {
            if block.end != NO_INDEX {
                occupied_pool.push((block.insn_offset, block.end));
            }
        }
    }
    false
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
    scratch.reset();
    let slots = &function.local_storage_slots;
    if slots.len() < 2 || slots.len() >= NO_INDEX as usize {
        return Vec::new();
    }
    let Some(selected) = selected else {
        return Vec::new();
    };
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
    scratch.blocks.resize(block_count + 1, BlockInfo::default());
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
        let Some(next_offset) = scratch.blocks[block_index]
            .insn_offset
            .checked_add(inst_count)
        else {
            return Vec::new();
        };
        if next_offset == NO_INDEX {
            return Vec::new();
        }
        scratch.blocks[block_index + 1].insn_offset = next_offset;
        for edge in selected_instructions::terminator_successors(&block.terminator) {
            let target_slot = edge.block.0 as usize;
            if target_slot >= block_count {
                return Vec::new();
            }
            let Some(next_count) = scratch.blocks[target_slot].pred_cursor.checked_add(1) else {
                return Vec::new();
            };
            scratch.blocks[target_slot].pred_cursor = next_count;
        }
    }
    let mut total_preds = 0u32;
    scratch.blocks[0].pred_offset = 0;
    for block_index in 0..block_count {
        let count = scratch.blocks[block_index].pred_cursor;
        scratch.blocks[block_index].pred_cursor = total_preds;
        let Some(next_total) = total_preds.checked_add(count) else {
            return Vec::new();
        };
        total_preds = next_total;
        scratch.blocks[block_index + 1].pred_offset = total_preds;
    }
    scratch.pred_blocks.resize(total_preds as usize, 0u32);
    for (block_index, block) in selected.blocks.iter().enumerate() {
        for edge in selected_instructions::terminator_successors(&block.terminator) {
            let target = edge.block.0 as usize;
            let cursor = scratch.blocks[target].pred_cursor;
            scratch.pred_blocks[cursor as usize] = block_index as u32;
            scratch.blocks[target].pred_cursor = cursor + 1;
        }
    }
    let Some(entry) = selected.block_index(selected.entry_block) else {
        return Vec::new();
    };
    if !scratch.order.is_sorted() {
        scratch.order.sort_unstable();
    }
    scratch.spans.resize(slots.len(), Lifetime::default());
    let mut confined_occupied: Vec<(u32, u32, u32)> = Vec::new();
    let Some(mut facts) = scratch.instruction_index.bind(selected) else {
        return Vec::new();
    };
    let order = &scratch.order;
    let spans = &mut scratch.spans[..slots.len()];
    let blocks = &scratch.blocks;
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
                                let first = scratch.accesses.len();
                                let slot_u32 = local_slot_index as u32;
                                if !spans[local_slot_index].pinned
                                    && address_uses::confined_accesses(
                                        function,
                                        &mut facts,
                                        block,
                                        point,
                                        address_uses::LocalAddress {
                                            slot,
                                            byte_offset: access.byte_offset,
                                            size: slots[local_slot_index].byte_size,
                                        },
                                        |row| scratch.accesses.push((slot_u32, row)),
                                    )
                                    .is_some()
                                {
                                    let accesses = &scratch.accesses[first..];
                                    let last_origin_use = accesses
                                        .iter()
                                        .filter(|(_, access)| access.block == block as u32)
                                        .map(|(_, access)| access.point)
                                        .max()
                                        .unwrap_or(point as u32);
                                    confined_occupied.push((
                                        slot_u32,
                                        blocks[block].insn_offset + point as u32,
                                        blocks[block].insn_offset + last_origin_use,
                                    ));
                                    for (_, confined) in accesses {
                                        if confined.block != block as u32 {
                                            let global_point = blocks[confined.block as usize]
                                                .insn_offset
                                                + confined.point;
                                            confined_occupied.push((
                                                slot_u32,
                                                global_point,
                                                global_point,
                                            ));
                                        }
                                    }
                                    continue;
                                }
                                // The address escaped. Discard every speculative
                                // access and pin the home through the ordinary path.
                                scratch.accesses.truncate(first);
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
                scratch.accesses.push((
                    local_slot_index as u32,
                    Access {
                        block: block as u32,
                        point: point as u32,
                        start: offset,
                        end,
                        write,
                    },
                ));
            } else {
                spans[local_slot_index].pinned = true;
            }
        }
    }
    // Order accesses by `(slot, block, point, write)` so reads (`write == false`)
    // strictly precede writes (`write == true`) at the same `(block, point)` and
    // each slot's accesses form one contiguous slice.
    if !scratch
        .accesses
        .is_sorted_by_key(|&(slot_idx, acc)| (slot_idx, acc.block, acc.point, acc.write))
    {
        scratch
            .accesses
            .sort_by_key(|&(slot_idx, acc)| (slot_idx, acc.block, acc.point, acc.write));
    }
    if confined_occupied.len() > 1
        && !confined_occupied.is_sorted_by_key(|&(slot_idx, ..)| slot_idx)
    {
        confined_occupied.sort_unstable_by_key(|&(slot_idx, ..)| slot_idx);
    }
    let mut access_cursor = 0usize;
    let mut confined_cursor = 0usize;
    for (slot_index, span) in scratch.spans[..slots.len()].iter_mut().enumerate() {
        let slot_u32 = slot_index as u32;
        while access_cursor < scratch.accesses.len() && scratch.accesses[access_cursor].0 < slot_u32
        {
            access_cursor += 1;
        }
        let access_start = access_cursor;
        while access_cursor < scratch.accesses.len()
            && scratch.accesses[access_cursor].0 == slot_u32
        {
            access_cursor += 1;
        }
        let access_end = access_cursor;

        while confined_cursor < confined_occupied.len()
            && confined_occupied[confined_cursor].0 < slot_u32
        {
            confined_cursor += 1;
        }
        let confined_start = confined_cursor;
        while confined_cursor < confined_occupied.len()
            && confined_occupied[confined_cursor].0 == slot_u32
        {
            confined_cursor += 1;
        }
        let confined_end = confined_cursor;

        if span.pinned {
            continue;
        }
        let occupied_start = scratch.occupied_pool.len();
        for &(_, start, end) in &confined_occupied[confined_start..confined_end] {
            scratch.occupied_pool.push((start, end));
        }
        let slot_accesses = &scratch.accesses[access_start..access_end];
        if solve_slot_accesses(
            slot_accesses,
            &mut scratch.blocks,
            &scratch.pred_blocks,
            entry,
            &mut scratch.solve_scratch,
            &mut scratch.occupied_pool,
        ) {
            span.pinned = true;
            scratch.occupied_pool.truncate(occupied_start);
            continue;
        }
        if scratch.occupied_pool.len() > occupied_start {
            coalesce_ranges_from(&mut scratch.occupied_pool, occupied_start);
            span.occupied_start =
                u32::try_from(occupied_start).expect("occupied range pool fits in u32");
            span.occupied_len = u32::try_from(scratch.occupied_pool.len() - occupied_start)
                .expect("occupied range slice fits in u32");
        }
    }
    color_with_scratch(
        slots,
        &mut scratch.spans[..slots.len()],
        &scratch.occupied_pool,
        &mut scratch.solve_scratch.pending,
        &mut scratch.groups,
        &mut scratch.homes,
    )
}

#[cfg(test)]
fn color(
    slots: &[SelectedLocalStorageSlot],
    spans: &mut [Lifetime],
    occupied_pool: &[(u32, u32)],
) -> Vec<u32> {
    let mut scratch = LocalOverlayScratch::default();
    color_with_scratch(
        slots,
        spans,
        occupied_pool,
        &mut scratch.solve_scratch.pending,
        &mut scratch.groups,
        &mut scratch.homes,
    )
}

/// Equal-geometry homes are interchangeable. In start order a new home
/// is necessary exactly when every existing home is still live. Thus the
/// number of homes equals peak occupancy, even for adversarial slot IDs.
fn color_intervals(
    candidates: &mut [u32],
    spans: &[Lifetime],
    occupied_pool: &[(u32, u32)],
    homes: &mut std::collections::BinaryHeap<std::cmp::Reverse<(u32, u32)>>,
) -> Vec<u32> {
    use std::cmp::Reverse;

    let start_key = |&index: &u32| (spans[index as usize].occupied(occupied_pool)[0].0, index);
    if !candidates.is_sorted_by_key(start_key) {
        candidates.sort_unstable_by_key(start_key);
    }
    homes.clear();
    let mut backing = Vec::new();
    for &index in candidates.iter() {
        let (start, end) = spans[index as usize].occupied(occupied_pool)[0];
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
    spans: &mut [Lifetime],
    occupied_pool: &[(u32, u32)],
    candidates: &mut Vec<u32>,
    groups: &mut Vec<(u32, u32)>,
    homes: &mut std::collections::BinaryHeap<std::cmp::Reverse<(u32, u32)>>,
) -> Vec<u32> {
    if slots.len() >= NO_INDEX as usize {
        return Vec::new();
    }
    candidates.clear();
    candidates.extend(
        (0..slots.len())
            .filter(|&slot_index| !spans[slot_index].pinned && spans[slot_index].occupied_len != 0)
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
            .all(|&index| spans[index as usize].occupied_len == 1)
    {
        return color_intervals(candidates, spans, occupied_pool, homes);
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
    groups.clear();
    for span in spans.iter_mut() {
        span.next_group_slot = NO_INDEX;
    }
    for &candidate_slot_index in candidates.iter() {
        let candidate = candidate_slot_index as usize;
        let candidate_occupied = spans[candidate].occupied(occupied_pool);
        let matched_group = groups
            .iter()
            .enumerate()
            .find_map(|(group_index, &(home_slot, _))| {
                let home = &slots[home_slot as usize];
                if home.byte_size < slots[candidate].byte_size
                    || home.alignment < slots[candidate].alignment
                {
                    return None;
                }
                let mut member_slot = home_slot;
                while member_slot != NO_INDEX {
                    let member = &spans[member_slot as usize];
                    if !disjoint_ranges(candidate_occupied, member.occupied(occupied_pool)) {
                        return None;
                    }
                    member_slot = member.next_group_slot;
                }
                Some((group_index, home_slot))
            });
        if let Some((group_index, home_slot)) = matched_group {
            if backing.is_empty() {
                backing.resize(slots.len(), NO_LOCAL_OVERLAY);
            }
            backing[candidate] = home_slot;
            let prev_tail = groups[group_index].1 as usize;
            spans[prev_tail].next_group_slot = candidate_slot_index;
            groups[group_index].1 = candidate_slot_index;
        } else {
            groups.push((candidate_slot_index, candidate_slot_index));
        }
    }
    backing
}

#[cfg(test)]
mod tests {
    use super::{
        Access, BlockInfo, Lifetime, LifetimeSolveScratch, NO_LOCAL_OVERLAY, coalesce_ranges_from,
        disjoint_ranges, solve_slot_accesses,
    };

    struct SolvedSpan {
        pinned: bool,
        occupied: Vec<(u32, u32)>,
    }

    impl SolvedSpan {
        fn disjoint(&self, other: &Self) -> bool {
            disjoint_ranges(&self.occupied, &other.occupied)
        }
    }

    fn build_blocks(predecessors: &[Vec<u32>], block_stride: u32) -> (Vec<BlockInfo>, Vec<u32>) {
        let mut blocks = vec![BlockInfo::default(); predecessors.len() + 1];
        let mut pred_blocks = Vec::new();
        for (index, row) in predecessors.iter().enumerate() {
            blocks[index].insn_offset = (index as u32) * block_stride;
            blocks[index].pred_offset = pred_blocks.len() as u32;
            pred_blocks.extend_from_slice(row);
        }
        blocks[predecessors.len()].insn_offset = (predecessors.len() as u32) * block_stride;
        blocks[predecessors.len()].pred_offset = pred_blocks.len() as u32;
        (blocks, pred_blocks)
    }

    fn span(accesses: &[(u32, u32, u32, u32, bool)], predecessors: &[Vec<u32>]) -> SolvedSpan {
        let mut sorted: Vec<(u32, Access)> = accesses
            .iter()
            .map(|&(block, point, start, end, write)| {
                (
                    0u32,
                    Access {
                        block,
                        point,
                        start,
                        end,
                        write,
                    },
                )
            })
            .collect();
        sorted.sort_by_key(|&(slot_idx, acc)| (slot_idx, acc.block, acc.point, acc.write));
        let (mut blocks, pred_blocks) = build_blocks(predecessors, 8);
        let mut solve_scratch = LifetimeSolveScratch::default();
        let mut occupied = Vec::new();
        let pinned = solve_slot_accesses(
            &sorted,
            &mut blocks,
            &pred_blocks,
            0,
            &mut solve_scratch,
            &mut occupied,
        );
        if !pinned {
            coalesce_ranges_from(&mut occupied, 0);
        }
        SolvedSpan { pinned, occupied }
    }

    fn pack_spans(items: &[SolvedSpan]) -> (Vec<Lifetime>, Vec<(u32, u32)>) {
        let mut pool = Vec::new();
        let spans = items
            .iter()
            .map(|item| {
                let start = pool.len() as u32;
                pool.extend_from_slice(&item.occupied);
                Lifetime {
                    occupied_start: start,
                    occupied_len: item.occupied.len() as u32,
                    pinned: item.pinned,
                    ..Default::default()
                }
            })
            .collect();
        (spans, pool)
    }

    #[test]
    fn overlay_scratch_reuses_small_buffers_and_releases_giant_functions() {
        let mut scratch = super::LocalOverlayScratch::default();
        scratch.pred_blocks.push(7);
        let capacity = scratch.pred_blocks.capacity();
        scratch.reset();
        assert!(scratch.pred_blocks.is_empty());
        assert_eq!(scratch.pred_blocks.capacity(), capacity);
        scratch.pred_blocks.resize(65537, 1);
        scratch.reset();
        assert_eq!(scratch.pred_blocks.capacity(), 0);
    }

    #[test]
    fn exclusive_arms_and_dead_writes() {
        let cfg = [vec![], vec![0], vec![0]];
        let first_span = span(&[(1, 0, 0, 8, true), (1, 5, 0, 8, false)], &cfg);
        let second_span = span(&[(2, 0, 0, 8, true), (2, 5, 0, 8, false)], &cfg);
        let clobber = span(&[(1, 3, 0, 8, true)], &cfg);
        assert!(!first_span.pinned && !second_span.pinned);
        assert!(first_span.disjoint(&second_span));
        assert!(!first_span.disjoint(&clobber));
    }

    #[test]
    fn loop_carried_partial_value_survives_intervening_stores() {
        let cfg = [vec![], vec![0, 2], vec![1]];
        let first_span = span(
            &[(0, 2, 0, 8, true), (1, 1, 0, 4, true), (1, 3, 0, 8, false)],
            &cfg,
        );
        let second_span = span(&[(2, 4, 0, 8, true)], &cfg);
        assert!(!first_span.pinned);
        assert!(!first_span.disjoint(&second_span));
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
        let mut solved = [
            span(&[(0, 0, 0, 8, true), (0, 5, 0, 8, true)], &cfg),
            span(&[(0, 4, 0, 8, true), (0, 6, 0, 8, false)], &cfg),
            span(&[(0, 2, 0, 8, true)], &cfg),
        ];
        solved[2].pinned = true;
        let (mut spans, pool) = pack_spans(&solved);
        assert!(super::color(&slots, &mut spans, &pool).is_empty());
        solved[0] = span(&[(0, 0, 0, 8, true)], &cfg);
        let (mut spans, pool) = pack_spans(&solved);
        assert_eq!(
            super::color(&slots, &mut spans, &pool),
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
            let mut pool = Vec::with_capacity(slots.len());
            let mut spans: Vec<_> = slots
                .iter()
                .map(|_| {
                    let range = intervals[choice % intervals.len()];
                    choice /= intervals.len();
                    let start = pool.len() as u32;
                    pool.push(range);
                    Lifetime {
                        occupied_start: start,
                        occupied_len: 1,
                        ..Default::default()
                    }
                })
                .collect();
            let peak = (0..4u32)
                .map(|point| {
                    pool.iter()
                        .filter(|&&(start, end)| start <= point && point <= end)
                        .count()
                })
                .max()
                .unwrap();
            let backing = super::color(&slots, &mut spans, &pool);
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
                    assert!(
                        home(index) != home(other)
                            || disjoint_ranges(
                                spans[index].occupied(&pool),
                                spans[other].occupied(&pool)
                            )
                    );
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
            .map(
                |(slot_index, (byte_size, alignment))| SelectedLocalStorageSlot {
                    id: LocalStorageSlotId::Spill {
                        register: VirtualRegisterId(slot_index as u32),
                    },
                    byte_size,
                    alignment,
                    reason: selected_instructions::StackSlotReason::for_test_slot(
                        LocalStorageSlotId::Spill {
                            register: VirtualRegisterId(slot_index as u32),
                        },
                    ),
                },
            )
            .collect();
        let pool = [(0, 1), (3, 5), (4, 6), (7, 8), (9, 10), (11, 12)];
        let mut lives: Vec<_> = (0..pool.len())
            .map(|slot_index| Lifetime {
                occupied_start: slot_index as u32,
                occupied_len: 1,
                ..Default::default()
            })
            .collect();
        lives[5].pinned = true;
        assert_eq!(
            super::color(&slots, &mut lives, &pool),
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
        let tested_span = span(&[(0, 1, 0, 4, true), (0, 2, 0, 8, false)], &cfg);
        assert!(tested_span.pinned);
    }

    #[test]
    fn twenty_four_block_loop_and_twenty_four_slot_coloring_parity() {
        // 24-block chain 0 -> 1 -> ... -> 23 with backedge 23 -> 1 (exceeds legacy 16-block cap).
        let mut cfg: Vec<Vec<u32>> = vec![Vec::new(); 24];
        for block_number in 1..24u32 {
            cfg[block_number as usize].push(block_number - 1);
        }
        cfg[1].push(23);
        let tested_span = span(
            &[(0, 2, 0, 8, true), (1, 1, 0, 4, true), (23, 3, 0, 8, false)],
            &cfg,
        );
        let mid_clobber = span(&[(12, 4, 0, 8, true)], &cfg);
        assert!(!tested_span.pinned);
        assert!(!tested_span.disjoint(&mid_clobber));

        // 24 uniform single-interval slots forming 3 parallel chains of 8 disjoint intervals:
        // peak occupancy = 3 -> exactly 3 physical homes (21 overlaid slots).
        let slots = uniform_slots(24);
        let mut pool = Vec::with_capacity(24);
        let mut lives: Vec<_> = (0..24u32)
            .map(|slot_index| {
                let stage = slot_index / 3;
                let start = stage * 10;
                let end = start + 5;
                pool.push((start, end));
                Lifetime {
                    occupied_start: slot_index,
                    occupied_len: 1,
                    ..Default::default()
                }
            })
            .collect();
        let backing = super::color(&slots, &mut lives, &pool);
        assert_eq!(backing.len(), 24);
        let shared = backing
            .iter()
            .filter(|&&block_number| block_number != NO_LOCAL_OVERLAY)
            .count();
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
        // must solve with zero per-block CFG state writes or boundary/pending allocations.
        let mut cfg: Vec<Vec<u32>> = vec![Vec::new(); 24];
        for block_number in 1..24u32 {
            cfg[block_number as usize].push(block_number - 1);
        }
        let (mut blocks, pred_blocks) = build_blocks(&cfg, 10);
        let mut scratch = LifetimeSolveScratch::default();

        // Block 3: dead store at 1, then store at 4..read at 7
        // Block 19: store at 2, read at 5, read at 8 (adjacent write at 2..8)
        let mut accesses: Vec<(u32, Access)> = [
            (19u32, 8u32, false),
            (3, 4, true),
            (3, 1, true),
            (19, 2, true),
            (3, 7, false),
            (19, 5, false),
        ]
        .into_iter()
        .map(|(block, point, write)| {
            (
                0u32,
                Access {
                    block,
                    point,
                    start: 0,
                    end: 8,
                    write,
                },
            )
        })
        .collect();
        accesses.sort_by_key(|&(slot_idx, acc)| (slot_idx, acc.block, acc.point, acc.write));
        let mut occupied = Vec::new();
        let pinned = solve_slot_accesses(
            &accesses,
            &mut blocks,
            &pred_blocks,
            0,
            &mut scratch,
            &mut occupied,
        );
        coalesce_ranges_from(&mut occupied, 0);
        assert!(!pinned);
        assert_eq!(occupied, vec![(31, 31), (34, 37), (192, 198)]);
        assert!(scratch.boundaries.is_empty());
        assert!(blocks.iter().all(|block| block.state == 0));
        assert!(scratch.pending.is_empty());

        // Partial-byte cross-block read on [4..8) while [0..4) stays block-local
        // must fall back to CFG liveness and mark block states.
        let mut mixed_accesses: Vec<(u32, Access)> = [
            (1u32, 2u32, 0u32, 8u32, true),
            (5, 1, 0, 4, true),
            (5, 3, 0, 8, false),
        ]
        .into_iter()
        .map(|(block, point, start, end, write)| {
            (
                0u32,
                Access {
                    block,
                    point,
                    start,
                    end,
                    write,
                },
            )
        })
        .collect();
        mixed_accesses.sort_by_key(|&(slot_idx, acc)| (slot_idx, acc.block, acc.point, acc.write));
        let mut mixed_occupied = Vec::new();
        let mixed_pinned = solve_slot_accesses(
            &mixed_accesses,
            &mut blocks,
            &pred_blocks,
            0,
            &mut scratch,
            &mut mixed_occupied,
        );
        coalesce_ranges_from(&mut mixed_occupied, 0);
        assert!(!mixed_pinned);
        assert_eq!(mixed_occupied, vec![(12, 53)]);
        assert!(blocks.iter().any(|block| block.state != 0));
    }

    #[test]
    fn same_point_read_and_write_preserves_backward_liveness() {
        // Block 0 writes at point 1; block 1 both writes and reads at the same
        // instruction point 2 (with the write pushed first), then reads at 5.
        // Backward liveness from the read at (1, 2) must stay live back to (0, 1).
        let cfg = [vec![], vec![0]];
        let tested_span = span(
            &[
                (0, 1, 0, 8, true),
                (1, 2, 0, 8, true),
                (1, 2, 0, 8, false),
                (1, 5, 0, 8, false),
            ],
            &cfg,
        );
        let intervening = span(&[(0, 5, 0, 8, true)], &cfg);
        assert!(!tested_span.pinned);
        assert_eq!(tested_span.occupied, vec![(1, 13)]);
        assert!(!tested_span.disjoint(&intervening));
    }
}
