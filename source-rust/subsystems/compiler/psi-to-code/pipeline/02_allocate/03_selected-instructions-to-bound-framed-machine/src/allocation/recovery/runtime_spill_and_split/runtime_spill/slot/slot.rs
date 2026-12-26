// Spill-slot assignment, non-interference checking, and same-slot copy/store elision.
//
// `assign` partitions a spilled victim's definitions and uses into independent
// reaching-definition windows using `reaching::DefinitionEntries` and union-find,
// then assigns each window either a reusable 8-byte `LocalStorageSlotId::Spill`
// or the victim's private slot:
// 1. Existing 8-byte spill slots are scanned once into `RawCandidateSlots` from
//    per-block slot summaries (`BlockSlotEvent`), invalidating any slot whose
//    address escapes into a non-load instruction or multiple owners.
// 2. For each window, we first try candidate slots connected by a 0..=2 copy
//    chain (`find_backward_spill_load_chain` / `find_forward_spill_store_chain`),
//    prioritizing loop-hot back-edge definitions over cold entry definitions, so
//    connected values coalesce into the same stack slot.
// 3. `shareable` proves non-interference between a window (`NEW`) and an existing
//    slot (`EXISTING`) with a 2-bit forward dataflow (fast-pathing entry-insensitive
//    blocks with zero graph walk).
// 4. `plan_same_slot_elisions` finds redundant `victim -> Copy* -> Store64(slot)`
//    and `Load64Frame(slot) -> Copy* -> def` chains on the assigned slot so
//    `rewrite.rs` can delete the dead copies/stores and rebind dead parameters.

// Scope boundary: only 8-byte naturally aligned scalar spill slots participate
// in slot sharing (`reuse_slots == true`). Packed vector spills and slots listed
// in `excluded_slots` always use a private slot.

use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterClassId, RegisterOperandAccess};
use selected_instructions::{
    LocalStorageSlotId, SelectedFunction, SelectedInstruction, SelectedInstructionId,
    SelectedInstructionKind, VirtualRegister, VirtualRegisterId,
};
use semantic_vocabulary::{IeeeFloatFormat, ScalarType};
use std::hash::{Hash, Hasher};

use super::{BitsConversion, RuntimeSpillError, StorageDefinition, StoragePosition};
pub(crate) mod reaching;
#[cfg(test)]
mod tests;
mod transport_and_elision;
mod window_summary;

use transport_and_elision::*;
pub(crate) use transport_and_elision::{
    bits_transport, entry_definitions, is_compiler_spill_store64, physical_definition,
};
use window_summary::*;

const INLINE_SPILL_DEDUP_LIMIT: usize = 16;

struct FnvKeyHasher(u64);

impl FnvKeyHasher {
    const OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
    const PRIME: u64 = 0x0100_0000_01b3;

    #[inline]
    fn hash_of<T: Hash>(value: &T) -> usize {
        let mut hasher = Self(Self::OFFSET);
        value.hash(&mut hasher);
        hasher.0 as usize
    }
}

impl Hasher for FnvKeyHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.0 ^= u64::from(byte);
            self.0 = self.0.wrapping_mul(Self::PRIME);
        }
    }

    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }
}

#[inline]
fn spill_u32_hash(value: u32) -> usize {
    let mut mixed = u64::from(value);
    mixed ^= mixed >> 16;
    mixed = mixed.wrapping_mul(0x045d_9f3b);
    mixed ^= mixed >> 16;
    mixed as usize
}

enum SmallU32Set {
    Inline {
        entries: [u32; INLINE_SPILL_DEDUP_LIMIT],
        count: usize,
    },
    Spilled {
        slots: Vec<u32>,
        occupied_count: usize,
    },
}

impl SmallU32Set {
    const EMPTY: u32 = u32::MAX;

    fn new() -> Self {
        Self::Inline {
            entries: [Self::EMPTY; INLINE_SPILL_DEDUP_LIMIT],
            count: 0,
        }
    }

    fn contains(&self, value: u32) -> bool {
        if value == Self::EMPTY {
            return false;
        }
        match self {
            Self::Inline { entries, count } => entries[..*count].contains(&value),
            Self::Spilled { slots, .. } => {
                let mask = slots.len() - 1;
                let mut slot_index = spill_u32_hash(value) & mask;
                loop {
                    let stored = slots[slot_index];
                    if stored == Self::EMPTY {
                        return false;
                    }
                    if stored == value {
                        return true;
                    }
                    slot_index = (slot_index + 1) & mask;
                }
            }
        }
    }

    fn insert(&mut self, value: u32) -> bool {
        if value == Self::EMPTY {
            return false;
        }
        match self {
            Self::Inline { entries, count } => {
                if entries[..*count].contains(&value) {
                    return false;
                }
                if *count < INLINE_SPILL_DEDUP_LIMIT {
                    entries[*count] = value;
                    *count += 1;
                    return true;
                }
                let mut slots = vec![Self::EMPTY; 64];
                for &existing in &entries[..*count] {
                    insert_u32_slot(&mut slots, existing);
                }
                let inserted = insert_u32_slot(&mut slots, value);
                let occupied_count = *count + usize::from(inserted);
                *self = Self::Spilled {
                    slots,
                    occupied_count,
                };
                inserted
            }
            Self::Spilled {
                slots,
                occupied_count,
            } => {
                if (*occupied_count + 1) * 10 >= slots.len() * 7 {
                    let mut grown = vec![Self::EMPTY; slots.len() * 2];
                    for &existing in slots.iter() {
                        if existing != Self::EMPTY {
                            insert_u32_slot(&mut grown, existing);
                        }
                    }
                    *slots = grown;
                }
                if insert_u32_slot(slots, value) {
                    *occupied_count += 1;
                    true
                } else {
                    false
                }
            }
        }
    }
}

fn insert_u32_slot(slots: &mut [u32], value: u32) -> bool {
    let mask = slots.len() - 1;
    let mut slot_index = spill_u32_hash(value) & mask;
    loop {
        let stored = slots[slot_index];
        if stored == SmallU32Set::EMPTY {
            slots[slot_index] = value;
            return true;
        }
        if stored == value {
            return false;
        }
        slot_index = (slot_index + 1) & mask;
    }
}

const EMPTY_INDEX_SLOT: u32 = u32::MAX;

fn push_unique_indexed<T: Eq + Hash>(
    out: &mut Vec<T>,
    index_slots: &mut Option<Vec<u32>>,
    value: T,
) {
    if let Some(slots) = index_slots.as_mut() {
        if (out.len() + 1) * 10 >= slots.len() * 7 {
            let new_len = slots.len() * 2;
            let mask = new_len - 1;
            let mut grown = vec![EMPTY_INDEX_SLOT; new_len];
            for (item_index, existing) in out.iter().enumerate() {
                let item_slot =
                    u32::try_from(item_index).expect("unique index table exceeded u32 limit");
                assert!(
                    item_slot != EMPTY_INDEX_SLOT,
                    "unique index table exceeded u32 limit"
                );
                let mut slot_index = FnvKeyHasher::hash_of(existing) & mask;
                while grown[slot_index] != EMPTY_INDEX_SLOT {
                    slot_index = (slot_index + 1) & mask;
                }
                grown[slot_index] = item_slot;
            }
            *slots = grown;
        }
        let mask = slots.len() - 1;
        let mut slot_index = FnvKeyHasher::hash_of(&value) & mask;
        loop {
            let existing_slot = slots[slot_index];
            if existing_slot == EMPTY_INDEX_SLOT {
                let item_index = out.len();
                let item_slot =
                    u32::try_from(item_index).expect("unique index table exceeded u32 limit");
                assert!(
                    item_slot != EMPTY_INDEX_SLOT,
                    "unique index table exceeded u32 limit"
                );
                out.push(value);
                slots[slot_index] = item_slot;
                return;
            }
            if out[existing_slot as usize] == value {
                return;
            }
            slot_index = (slot_index + 1) & mask;
        }
    }
    if out.contains(&value) {
        return;
    }
    out.push(value);
    if out.len() > INLINE_SPILL_DEDUP_LIMIT {
        let slot_count = (out.len() * 2).next_power_of_two().max(64);
        let mask = slot_count - 1;
        let mut slots = vec![EMPTY_INDEX_SLOT; slot_count];
        for (item_index, existing) in out.iter().enumerate() {
            let item_slot =
                u32::try_from(item_index).expect("unique index table exceeded u32 limit");
            assert!(
                item_slot != EMPTY_INDEX_SLOT,
                "unique index table exceeded u32 limit"
            );
            let mut slot_index = FnvKeyHasher::hash_of(existing) & mask;
            while slots[slot_index] != EMPTY_INDEX_SLOT {
                slot_index = (slot_index + 1) & mask;
            }
            slots[slot_index] = item_slot;
        }
        *index_slots = Some(slots);
    }
}

#[derive(Debug, Default)]
pub(crate) struct BlockUsePositions {
    pub unpinned: Vec<usize>, // Ascending instruction indices with unpinned uses.
    pub pinned: Vec<usize>,   // Ascending instruction indices with fixed-view uses.
    pub dedicated: Vec<usize>, // Ascending instruction indices with early-clobber tied uses.
    pub end_of_block: bool,   // True when a terminator or outgoing edge binding reloads the victim.
    pub flexible: bool,       // True when any use in the block has no fixed view.
}

impl BlockUsePositions {
    /// A shared operand reads the register loaded at the first unpinned
    /// use since the previous clobber. A clobber closes its span *after*
    /// that instruction's uses. Pinned and dedicated loads stand alone.
    fn reload_index(&self, index: usize, shared: bool, closes: &[usize]) -> usize {
        if !shared
            || self.pinned.binary_search(&index).is_ok()
            || self.dedicated.binary_search(&index).is_ok()
        {
            return index;
        }
        let first = closes[..closes.partition_point(|&close| close < index)]
            .last()
            .map_or(0, |close| {
                self.unpinned.partition_point(|point| point <= close)
            });
        // Callers visit the union of pinned, dedicated and unpinned uses.
        self.unpinned[first]
    }

    pub(crate) fn record_use(&mut self, instruction_index: usize, fixed_view: bool) {
        let recorded = if fixed_view {
            &mut self.pinned
        } else {
            self.flexible = true;
            &mut self.unpinned
        };
        if recorded.last() != Some(&instruction_index) {
            recorded.push(instruction_index);
        }
    }
}

pub(crate) fn instruction_block(
    function: &SelectedFunction,
    instruction: SelectedInstructionId,
) -> Option<usize> {
    function.blocks.instruction_block(instruction).or_else(|| {
        function
            .blocks
            .iter()
            .position(|block| super::control(&block.terminator).0.id == instruction)
    })
}

#[derive(Debug)]
pub(crate) struct Assignment {
    pub stores: Vec<LocalStorageSlotId>, // Indexed by `definitions[i]`.
    block_loads: Vec<BlockLoadRange>,    // Indexed by block (empty when every load uses `private`).
    load_instructions: Vec<(usize, LocalStorageSlotId)>, // Flat CSR of sorted `(inst_idx, slot)` pairs per block.
    pub declares_private: bool, // True iff `private` must be pushed into `local_storage_slots`.
    pub private: LocalStorageSlotId, // Fallback `LocalStorageSlotId::Spill { register: victim }`.
    /// Per-block instruction IDs belonging to redundant same-slot spill copy
    /// chains that `apply_runtime_spill` elides directly.
    pub elided_instructions: Vec<(usize, SelectedInstructionId)>,
    /// Definition indices whose `Store64` is redundant because the defined
    /// register already comes from the assigned spill slot with no intervening write.
    pub elided_stores: Vec<usize>,
    /// `(block_index, old_argument, new_argument, parameter)` rewrites for
    /// dead-parameter `SelectedValueTransport::Registers` bindings whose
    /// argument copy instruction is in `elided_instructions`.
    pub binding_rewrites: Vec<(
        usize,
        VirtualRegisterId,
        VirtualRegisterId,
        VirtualRegisterId,
    )>,
}

#[derive(Debug, Clone, Copy, Default)]
struct BlockLoadRange {
    start: u32,
    end: u32,
    end_of_block: Option<LocalStorageSlotId>,
}

impl Assignment {
    pub(crate) fn store_slot(&self, definition: usize) -> LocalStorageSlotId {
        self.stores[definition]
    }

    #[inline]
    pub(super) fn block_load_instructions(&self, block: usize) -> &[(usize, LocalStorageSlotId)] {
        let Some(range) = self.block_loads.get(block) else {
            return &[];
        };
        if range.start == range.end {
            &[]
        } else {
            &self.load_instructions[range.start as usize..range.end as usize]
        }
    }

    #[inline]
    pub(super) fn has_end_of_block_load(&self, block: usize) -> bool {
        self.block_loads
            .get(block)
            .is_some_and(|range| range.end_of_block.is_some())
    }

    pub(crate) fn load_slot(&self, block: usize, index: usize) -> LocalStorageSlotId {
        let instructions = self.block_load_instructions(block);
        instructions
            .binary_search_by_key(&index, |&(inst_idx, _)| inst_idx)
            .ok()
            .map(|pos| instructions[pos].1)
            .unwrap_or(self.private)
    }

    pub(crate) fn end_of_block_slot(&self, block: usize) -> LocalStorageSlotId {
        self.block_loads
            .get(block)
            .and_then(|loads| loads.end_of_block)
            .unwrap_or(self.private)
    }

    pub(crate) fn for_each_load_slot(&self, mut visit: impl FnMut(LocalStorageSlotId)) {
        for &(_, slot) in &self.load_instructions {
            visit(slot);
        }
        for loads in &self.block_loads {
            if let Some(slot) = loads.end_of_block {
                visit(slot);
            }
        }
    }

    #[cfg(test)]
    pub(crate) fn fill_load_slots(&mut self, replacement: LocalStorageSlotId) {
        for (_, slot) in &mut self.load_instructions {
            *slot = replacement;
        }
        for loads in &mut self.block_loads {
            if let Some(slot) = &mut loads.end_of_block {
                *slot = replacement;
            }
        }
    }
}

const EXISTING: u8 = 1;
const NEW: u8 = 2;

#[derive(Debug, Clone, Copy)]
enum Event {
    ExistingStore,
    ExistingLoad,
    TerminalLoad,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum StorePosition {
    Boundary,
    Instruction(usize),
}

const CANDIDATE_BLOCK_TERMINAL_LOAD: u8 = 1 << 0;
const CANDIDATE_BLOCK_HAS_LOAD: u8 = 1 << 1;
const CANDIDATE_BLOCK_NEEDS_ENTRY_CLEAN: u8 = 1 << 2;

#[derive(Clone, Copy)]
struct CandidateBlockSummary {
    block_index: usize,
    access_start: u32,
    access_end: u32,
    last_store: Option<usize>,
    flags: u8,
}

impl CandidateBlockSummary {
    #[inline]
    fn has_terminal_load(self) -> bool {
        (self.flags & CANDIDATE_BLOCK_TERMINAL_LOAD) != 0
    }

    #[inline]
    fn has_load(self) -> bool {
        (self.flags & CANDIDATE_BLOCK_HAS_LOAD) != 0
    }

    #[inline]
    fn needs_entry_clean(self) -> bool {
        (self.flags & CANDIDATE_BLOCK_NEEDS_ENTRY_CLEAN) != 0
    }
}

struct CandidateAccesses {
    flat_accesses: Vec<(usize, Event)>,
    blocks: Vec<CandidateBlockSummary>,
    is_entry_insensitive: bool,
}

impl CandidateAccesses {
    #[inline]
    fn block(&self, block_index: usize) -> Option<CandidateBlockSummary> {
        self.blocks
            .binary_search_by_key(&block_index, |summary| summary.block_index)
            .ok()
            .map(|pos| self.blocks[pos])
    }

    #[inline]
    fn block_accesses(&self, block_index: usize) -> &[(usize, Event)] {
        self.block(block_index).map_or(&[], |summary| {
            &self.flat_accesses[summary.access_start as usize..summary.access_end as usize]
        })
    }

    #[inline]
    fn has_terminal_load(&self, block_index: usize) -> bool {
        self.block(block_index)
            .is_some_and(CandidateBlockSummary::has_terminal_load)
    }

    #[inline]
    fn needs_entry_clean(&self, block_index: usize) -> bool {
        !self.is_entry_insensitive
            && self
                .block(block_index)
                .is_some_and(CandidateBlockSummary::needs_entry_clean)
    }
}

struct SparseBlockTable<T> {
    items: Vec<T>,
    block_ranges: Vec<(usize, u32, u32)>,
}

impl<T> SparseBlockTable<T> {
    fn from_sorted_pairs(pairs: Vec<(usize, T)>) -> Self {
        let mut items = Vec::with_capacity(pairs.len());
        let mut block_ranges = Vec::new();
        let mut iter = pairs.into_iter().peekable();
        while let Some(&(block_index, _)) = iter.peek() {
            let start = items.len() as u32;
            while let Some((current_block, value)) = iter.next_if(|(b, _)| *b == block_index) {
                let _ = current_block;
                items.push(value);
            }
            let end = items.len() as u32;
            block_ranges.push((block_index, start, end));
        }
        Self {
            items,
            block_ranges,
        }
    }

    #[inline]
    fn block_slice(&self, block_index: usize) -> &[T] {
        match self.block_ranges.as_slice() {
            [] => &[],
            [(single_block, start, end)] => {
                if *single_block == block_index {
                    &self.items[*start as usize..*end as usize]
                } else {
                    &[]
                }
            }
            ranges => match ranges.binary_search_by_key(&block_index, |&(b, _, _)| b) {
                Ok(pos) => {
                    let (_, start, end) = ranges[pos];
                    &self.items[start as usize..end as usize]
                }
                Err(_) => &[],
            },
        }
    }
}

#[derive(Clone, Copy, Default)]
struct BlockLoadMark {
    range: (u32, u32),
    end_of_block: bool,
}

#[derive(Default)]
struct BlockLoadMarks {
    items: Vec<usize>,
    touched_blocks: Vec<usize>,
}

impl BlockLoadMarks {
    fn clear_all(&mut self) {
        self.items.clear();
        self.touched_blocks.clear();
    }

    fn rebuild(
        &mut self,
        blocks: &mut [ReuseBlockSlot],
        window_positions: &[(usize, usize, bool)],
        window_ends: &[usize],
    ) {
        for block_index in self.touched_blocks.drain(..) {
            blocks[block_index].load_mark = BlockLoadMark::default();
        }
        self.items.clear();
        let mut prev: Option<(usize, usize)> = None;
        let mut sorted = true;
        for &(block_index, index, is_emitted) in window_positions {
            if !is_emitted {
                continue;
            }
            if let Some(previous) = prev
                && (block_index, index) <= previous
            {
                sorted = false;
                break;
            }
            prev = Some((block_index, index));
        }
        if sorted {
            let mut active_block: Option<(usize, u32)> = None;
            for &(block_index, index, is_emitted) in window_positions {
                if !is_emitted {
                    continue;
                }
                if let Some((current, start)) = active_block {
                    if current != block_index {
                        let end = self.items.len() as u32;
                        blocks[current].load_mark.range = (start, end);
                        self.touched_blocks.push(current);
                        active_block = Some((block_index, end));
                    }
                } else {
                    active_block = Some((block_index, self.items.len() as u32));
                }
                self.items.push(index);
            }
            if let Some((current, start)) = active_block {
                let end = self.items.len() as u32;
                blocks[current].load_mark.range = (start, end);
                self.touched_blocks.push(current);
            }
        } else {
            let mut pairs: Vec<(usize, usize)> = window_positions
                .iter()
                .filter_map(|&(block_index, index, is_emitted)| {
                    is_emitted.then_some((block_index, index))
                })
                .collect();
            pairs.sort_unstable();
            pairs.dedup();
            let mut cursor = 0usize;
            while cursor < pairs.len() {
                let block_index = pairs[cursor].0;
                let start = self.items.len() as u32;
                while cursor < pairs.len() && pairs[cursor].0 == block_index {
                    self.items.push(pairs[cursor].1);
                    cursor += 1;
                }
                let end = self.items.len() as u32;
                blocks[block_index].load_mark.range = (start, end);
                self.touched_blocks.push(block_index);
            }
        }
        for &block_index in window_ends {
            let mark = &mut blocks[block_index].load_mark;
            let already_touched = mark.range.0 != mark.range.1 || mark.end_of_block;
            mark.end_of_block = true;
            if !already_touched {
                self.touched_blocks.push(block_index);
            }
        }
    }

    #[inline]
    fn block_slice(&self, blocks: &[ReuseBlockSlot], block_index: usize) -> &[usize] {
        let (start, end) = blocks[block_index].load_mark.range;
        if start == end {
            &[]
        } else {
            &self.items[start as usize..end as usize]
        }
    }

    #[inline]
    fn has_any_loads(&self) -> bool {
        !self.touched_blocks.is_empty()
    }

    #[inline]
    fn touched_blocks(&self) -> &[usize] {
        &self.touched_blocks
    }
}

const WINDOW_BLOCK_BOUNDARY_STORE: u8 = 1 << 0;
const WINDOW_BLOCK_HAS_LOADS: u8 = 1 << 1;
const WINDOW_BLOCK_NEEDS_ENTRY_NEW: u8 = 1 << 2;

#[derive(Clone, Copy, Default)]
struct WindowBlockSummary {
    anchored_stores: (u32, u32),
    last_store: Option<StorePosition>,
    flags: u8,
}

impl WindowBlockSummary {
    #[inline]
    fn boundary_store(self) -> bool {
        self.flags & WINDOW_BLOCK_BOUNDARY_STORE != 0
    }

    #[inline]
    fn has_loads(self) -> bool {
        self.flags & WINDOW_BLOCK_HAS_LOADS != 0
    }

    #[inline]
    fn needs_entry_new(self) -> bool {
        self.flags & WINDOW_BLOCK_NEEDS_ENTRY_NEW != 0
    }
}

#[derive(Default)]
struct WindowSummary {
    anchored_store_items: Vec<usize>,
    active_blocks: Vec<usize>,
    is_entry_insensitive: bool,
}

impl WindowSummary {
    fn clear_all(&mut self) {
        self.anchored_store_items.clear();
        self.active_blocks.clear();
        self.is_entry_insensitive = true;
    }

    #[inline]
    fn anchored_stores_of(&self, blocks: &[ReuseBlockSlot], block_index: usize) -> &[usize] {
        let (start, end) = blocks[block_index].window.anchored_stores;
        if start == end {
            &[]
        } else {
            &self.anchored_store_items[start as usize..end as usize]
        }
    }

    fn reset(&mut self, blocks: &mut [ReuseBlockSlot]) {
        for &b in &self.active_blocks {
            blocks[b].window = WindowBlockSummary::default();
        }
        self.anchored_store_items.clear();
        self.active_blocks.clear();
        self.is_entry_insensitive = true;
    }
}

// Packed per-block byte layout for `ReuseBlockSlot::shareable_state`:
// bits 0..2 = entry state (`EXISTING` | `NEW`), bits 2..4 = exit state,
// bit 4 = has explicit exit store, bit 5 = queued in `pending`, bit 6 = recorded in `touched`.
const SCRATCH_ENTRY_MASK: u8 = 0x03;
const SCRATCH_EXIT_SHIFT: u8 = 2;
const SCRATCH_EXIT_MASK: u8 = 0x0C;
const SCRATCH_HAS_EXIT: u8 = 0x10;
const SCRATCH_QUEUED: u8 = 0x20;
const SCRATCH_DIRTY: u8 = 0x40;

#[derive(Default)]
struct ShareableScratch {
    touched: Vec<u32>,
    pending: std::collections::VecDeque<u32>,
}

impl ShareableScratch {
    fn clear_all(&mut self) {
        self.touched.clear();
        self.pending.clear();
    }

    #[inline]
    fn mark_touched(&mut self, blocks: &mut [ReuseBlockSlot], block: usize) {
        if (blocks[block].shareable_state & SCRATCH_DIRTY) == 0 {
            blocks[block].shareable_state |= SCRATCH_DIRTY;
            self.touched.push(block as u32);
        }
    }

    #[inline]
    fn set_exit_and_queue(&mut self, blocks: &mut [ReuseBlockSlot], block: usize, exit: u8) {
        self.mark_touched(blocks, block);
        let s = &mut blocks[block].shareable_state;
        *s = (*s & !SCRATCH_EXIT_MASK) | ((exit & 0x03) << SCRATCH_EXIT_SHIFT) | SCRATCH_HAS_EXIT;
        if (*s & SCRATCH_QUEUED) == 0 {
            *s |= SCRATCH_QUEUED;
            self.pending.push_back(block as u32);
        }
    }

    #[inline]
    fn entry(blocks: &[ReuseBlockSlot], block: usize) -> u8 {
        blocks[block].shareable_state & SCRATCH_ENTRY_MASK
    }

    #[inline]
    fn exit_or_entry(blocks: &[ReuseBlockSlot], block: usize) -> u8 {
        let s = blocks[block].shareable_state;
        if (s & SCRATCH_HAS_EXIT) != 0 {
            (s & SCRATCH_EXIT_MASK) >> SCRATCH_EXIT_SHIFT
        } else {
            s & SCRATCH_ENTRY_MASK
        }
    }

    fn reset(&mut self, blocks: &mut [ReuseBlockSlot]) {
        self.pending.clear();
        for b in self.touched.drain(..) {
            blocks[b as usize].shareable_state = 0;
        }
    }
}

#[derive(Clone, Copy, Default)]
struct ReuseBlockSlot {
    successors: BlockSuccessors,
    load_mark: BlockLoadMark,
    window: WindowBlockSummary,
    shareable_state: u8,
    has_settlement: bool,
}

struct WindowUse {
    block: usize,
    index: usize,
    window: Option<usize>,
    reload: usize,
}

#[derive(Clone, Copy)]
struct CandidateSlotEntry {
    slot: LocalStorageSlotId,
    affinity_stamp: u32,
}

#[derive(Clone, Copy, Default)]
pub(super) struct InstEffectWord {
    mem: u64,
    call: u64,
}

/// Reusable per-function scratch for `slot::assign` across batched spills in a
/// single recovery round.
///
/// `block_positions` and per-block `successors` depend only on CFG edges
/// (invariant across the entire function recovery loop). `candidate_slots` and
/// `raw_slots` depend only on the immutable `Arc<SelectedFunction>` snapshot
/// and are reused across every spill in the same batch until a rewrite changes
/// the `Arc`.
#[derive(Default)]
pub(crate) struct BatchSlotReuseScratch {
    snapshot_function: Option<std::sync::Arc<SelectedFunction>>,
    block_positions: Vec<u32>,
    blocks: Vec<ReuseBlockSlot>,
    candidate_slots: Vec<CandidateSlotEntry>,
    raw_slots: Option<RawCandidateSlots>,
    scratch: ShareableScratch,
    load_marks: BlockLoadMarks,
    summary: WindowSummary,
    scratch_indices: Vec<usize>,
    affinity_slot_indices: Vec<usize>,
    next_affinity_stamp: u32,
    pub(super) reload_span_snapshot: Option<super::derivation::ReloadSpanSnapshot>,
    pub(super) call_boundary_snapshot: Option<super::derivation::CallBoundarySnapshot>,
    origin_index: Option<selected_instructions::compaction::OriginInstructionIndex>,
    settlement_blocks_ready: bool,
    inst_effect_bits: Vec<InstEffectWord>,
    inst_effect_bits_ready: bool,
}

#[inline]
fn inst_has_mem(bits: &[InstEffectWord], id: SelectedInstructionId) -> bool {
    let idx = id.0 as usize;
    bits.get(idx >> 6)
        .is_some_and(|word| (word.mem & (1u64 << (idx & 63))) != 0)
}

#[inline]
fn inst_has_mem_or_call(bits: &[InstEffectWord], id: SelectedInstructionId) -> bool {
    let idx = id.0 as usize;
    bits.get(idx >> 6)
        .is_some_and(|word| ((word.mem | word.call) & (1u64 << (idx & 63))) != 0)
}

fn fill_inst_effect_bits(function: &SelectedFunction, bits: &mut Vec<InstEffectWord>) {
    bits.clear();
    for access in &function.memory_accesses {
        let idx = access.instruction.0 as usize;
        let word = idx >> 6;
        if word >= bits.len() {
            bits.resize(word + 1, InstEffectWord::default());
        }
        bits[word].mem |= 1u64 << (idx & 63);
    }
    for call in &function.calls {
        let idx = call.instruction.0 as usize;
        let word = idx >> 6;
        if word >= bits.len() {
            bits.resize(word + 1, InstEffectWord::default());
        }
        bits[word].call |= 1u64 << (idx & 63);
    }
}

#[cfg(test)]
fn build_inst_effect_bits(function: &SelectedFunction) -> Vec<InstEffectWord> {
    let mut bits = Vec::new();
    fill_inst_effect_bits(function, &mut bits);
    bits
}

impl BatchSlotReuseScratch {
    pub(crate) fn clear_for_next_function(&mut self) {
        self.snapshot_function = None;
        self.block_positions.clear();
        self.blocks.clear();
        self.candidate_slots.clear();
        self.raw_slots = None;
        self.scratch.clear_all();
        self.load_marks.clear_all();
        self.summary.clear_all();
        self.scratch_indices.clear();
        self.affinity_slot_indices.clear();
        self.next_affinity_stamp = 0;
        self.reload_span_snapshot = None;
        self.call_boundary_snapshot = None;
        self.origin_index = None;
        self.settlement_blocks_ready = false;
        self.inst_effect_bits.clear();
        self.inst_effect_bits_ready = false;
    }

    pub(super) fn prepare_snapshot_tables(
        &mut self,
        function_arc: Option<&std::sync::Arc<SelectedFunction>>,
    ) {
        let snapshot_matches = function_arc.is_some_and(|arc| {
            self.snapshot_function
                .as_ref()
                .is_some_and(|existing| std::sync::Arc::ptr_eq(existing, arc))
        });
        if !snapshot_matches {
            self.snapshot_function = function_arc.map(std::sync::Arc::clone);
            self.candidate_slots.clear();
            self.raw_slots = None;
            self.reload_span_snapshot = None;
            self.call_boundary_snapshot = None;
            self.origin_index = None;
            self.settlement_blocks_ready = false;
            self.inst_effect_bits_ready = false;
            self.next_affinity_stamp = 0;
        }
    }

    fn prepare_for_function(
        &mut self,
        function: &SelectedFunction,
        function_arc: Option<&std::sync::Arc<SelectedFunction>>,
    ) {
        let block_count = function.blocks.len();
        if self.blocks.len() != block_count {
            let max_block_id = function
                .blocks
                .iter()
                .map(|block| block.id.0 as usize)
                .max()
                .unwrap_or(0);
            self.block_positions.clear();
            self.block_positions.resize(max_block_id + 1, u32::MAX);
            for (block_index, block) in function.blocks.iter().enumerate() {
                self.block_positions[block.id.0 as usize] = block_index as u32;
            }
            self.blocks.clear();
            self.blocks.reserve(block_count);
            for block in &function.blocks {
                let mut row = BlockSuccessors::default();
                for successor in super::control(&block.terminator).1.into_iter().flatten() {
                    if let Some(&pos) = self.block_positions.get(successor.block.0 as usize)
                        && pos != u32::MAX
                    {
                        row.push(pos);
                    }
                }
                self.blocks.push(ReuseBlockSlot {
                    successors: row,
                    load_mark: BlockLoadMark::default(),
                    window: WindowBlockSummary::default(),
                    shareable_state: 0,
                    has_settlement: false,
                });
            }
            self.scratch.clear_all();
            self.load_marks.clear_all();
            self.summary.clear_all();
            self.settlement_blocks_ready = false;
        }
        let snapshot_matches = function_arc.is_some_and(|arc| {
            self.snapshot_function
                .as_ref()
                .is_some_and(|existing| std::sync::Arc::ptr_eq(existing, arc))
        });
        if !snapshot_matches
            || (self.candidate_slots.is_empty()
                && !function.local_storage_slots.is_empty()
                && self.raw_slots.is_none())
        {
            if !snapshot_matches {
                self.reload_span_snapshot = None;
                self.call_boundary_snapshot = None;
                self.origin_index = None;
                self.settlement_blocks_ready = false;
                self.inst_effect_bits_ready = false;
            }
            self.snapshot_function = function_arc.map(std::sync::Arc::clone);
            self.candidate_slots.clear();
            let mut seen_candidate_registers = SmallU32Set::new();
            for slot in &function.local_storage_slots {
                if slot.byte_size == 8
                    && slot.alignment == 8
                    && let LocalStorageSlotId::Spill { register } = slot.id
                    && seen_candidate_registers.insert(register.0)
                {
                    self.candidate_slots.push(CandidateSlotEntry {
                        slot: slot.id,
                        affinity_stamp: 0,
                    });
                }
            }
            self.raw_slots = None;
            self.next_affinity_stamp = 0;
        }
    }
}

pub(crate) struct SlotAssignmentRequest<'a> {
    pub(crate) function: &'a SelectedFunction,
    pub(crate) function_arc: Option<&'a std::sync::Arc<SelectedFunction>>,
    pub(crate) victim: VirtualRegisterId,
    pub(crate) definitions: &'a [StorageDefinition],
    pub(crate) uses: &'a [BlockUsePositions],
    pub(crate) shared_reload: &'a [bool],
    pub(crate) span_closes: &'a super::derivation::SparseBlockLists<usize>,
    pub(crate) dominance: &'a super::BlockDominance,
    pub(crate) victim_dead_after_spill: bool,
    pub(crate) reuse_slots: bool,
    pub(crate) excluded_slots: &'a [LocalStorageSlotId],
    pub(crate) slot_scratch: Option<&'a mut BatchSlotReuseScratch>,
}

pub(crate) fn assign(request: SlotAssignmentRequest<'_>) -> Assignment {
    let SlotAssignmentRequest {
        function,
        function_arc,
        victim,
        definitions,
        uses,
        shared_reload,
        span_closes,
        dominance,
        victim_dead_after_spill,
        reuse_slots,
        excluded_slots,
        slot_scratch,
    } = request;
    let private = LocalStorageSlotId::Spill { register: victim };
    let block_count = function.blocks.len();
    let mut local_scratch;
    let reuse = match slot_scratch {
        Some(reuse) => reuse,
        None => {
            local_scratch = BatchSlotReuseScratch::default();
            &mut local_scratch
        }
    };
    let mut excluded_spill_registers = SmallU32Set::new();
    let mut has_eligible_candidate = false;
    if reuse_slots {
        reuse.prepare_for_function(function, function_arc);
        excluded_spill_registers.insert(victim.0);
        for &slot_id in excluded_slots {
            if let LocalStorageSlotId::Spill { register } = slot_id {
                excluded_spill_registers.insert(register.0);
            }
        }
        has_eligible_candidate = reuse.candidate_slots.iter().any(|entry| match entry.slot {
            LocalStorageSlotId::Spill { register } => {
                !excluded_spill_registers.contains(register.0)
            }
            LocalStorageSlotId::InvocationResult { .. }
            | LocalStorageSlotId::InvocationArgument { .. }
            | LocalStorageSlotId::StructuralParameter { .. }
            | LocalStorageSlotId::StructuralBlockParameter { .. }
            | LocalStorageSlotId::Structural { .. }
            | LocalStorageSlotId::StructuralCallArgument { .. }
            | LocalStorageSlotId::EdgeSnapshot { .. }
            | LocalStorageSlotId::Boundary { .. }
            | LocalStorageSlotId::BoundaryResult { .. }
            | LocalStorageSlotId::Inlined { .. }
            | LocalStorageSlotId::WideScalar { .. }
            | LocalStorageSlotId::WideScratch { .. } => false,
        });
    }
    if !has_eligible_candidate {
        let mut any_emitted_load = false;
        if definitions.is_empty() {
            for (block_index, block) in function.blocks.iter().enumerate() {
                let positions = &uses[block_index];
                if positions.end_of_block {
                    any_emitted_load = true;
                    break;
                }
                if positions.unpinned.is_empty()
                    && positions.pinned.is_empty()
                    && positions.dedicated.is_empty()
                {
                    continue;
                }
                for &index in positions
                    .unpinned
                    .iter()
                    .chain(&positions.pinned)
                    .chain(&positions.dedicated)
                {
                    if index < block.instructions.len()
                        && positions.reload_index(
                            index,
                            shared_reload[block_index],
                            span_closes.block_slice(block_index),
                        ) == index
                    {
                        any_emitted_load = true;
                        break;
                    }
                }
                if any_emitted_load {
                    break;
                }
            }
        }
        return Assignment {
            stores: vec![private; definitions.len()],
            block_loads: Vec::new(),
            load_instructions: Vec::new(),
            declares_private: !definitions.is_empty() || any_emitted_load,
            private,
            elided_instructions: Vec::new(),
            elided_stores: Vec::new(),
            binding_rewrites: Vec::new(),
        };
    }
    let mut raw_anchored: Vec<(usize, (usize, usize))> = Vec::new();
    let mut raw_boundary: Vec<(usize, usize)> = Vec::new();
    let mut def_blocks: Vec<usize> = Vec::with_capacity(definitions.len());
    for (definition, storage) in definitions.iter().enumerate() {
        match storage.position {
            StoragePosition::BlockStart => {
                def_blocks.push(storage.block_index);
                raw_boundary.push((storage.block_index, definition));
            }
            StoragePosition::AfterInstruction(anchor)
            | StoragePosition::AfterUseDef {
                instruction: anchor,
                ..
            } => {
                if let Some(index) = function
                    .blocks
                    .instruction_index_in_block(storage.block_index, anchor)
                {
                    def_blocks.push(storage.block_index);
                    raw_anchored.push((storage.block_index, (index, definition)));
                }
            }
        }
    }
    if def_blocks.len() > 1 {
        def_blocks.sort_unstable();
        def_blocks.dedup();
    }
    if raw_boundary.len() > 1 {
        raw_boundary.sort_unstable();
    }
    if raw_anchored.len() > 1 {
        raw_anchored.sort_unstable();
    }
    let boundary = SparseBlockTable::from_sorted_pairs(raw_boundary);
    let anchored = SparseBlockTable::from_sorted_pairs(raw_anchored);
    const NO_WINDOW: u32 = u32::MAX;
    let mut window_uses = Vec::new();
    let mut window_of_end: Vec<u32> = vec![NO_WINDOW; block_count];
    let mut parent: Vec<u32> = (0..definitions.len())
        .map(|definition| u32::try_from(definition).expect("definition index fits in u32"))
        .collect();
    let mut sampled: Vec<usize> = Vec::new();
    if definitions.len() == 1 {
        // Fast path for single-definition SSA values: `require_dominated_uses`
        // already proved definition 0 dominates every use, so all uses belong
        // to window 0 without running a full-CFG reaching-definitions fixpoint.
        for (block_index, block) in function.blocks.iter().enumerate() {
            let positions = &uses[block_index];
            let non_empty_lists = usize::from(!positions.unpinned.is_empty())
                + usize::from(!positions.pinned.is_empty())
                + usize::from(!positions.dedicated.is_empty());
            if non_empty_lists == 0 && !positions.end_of_block {
                continue;
            }
            sampled.clear();
            sampled.extend(
                positions
                    .unpinned
                    .iter()
                    .chain(&positions.pinned)
                    .chain(&positions.dedicated)
                    .copied(),
            );
            if non_empty_lists > 1 {
                sampled.sort_unstable();
                sampled.dedup();
            }
            let inst_len = block.instructions.len();
            for &index in &sampled {
                if index >= inst_len {
                    break;
                }
                window_uses.push(WindowUse {
                    block: block_index,
                    index,
                    window: Some(0),
                    reload: positions.reload_index(
                        index,
                        shared_reload[block_index],
                        span_closes.block_slice(block_index),
                    ),
                });
            }
            if positions.end_of_block {
                window_of_end[block_index] = 0;
            }
        }
    } else {
        let mut last_definitions = vec![reaching::NO_LAST_DEFINITION; block_count];
        for &block_index in &def_blocks {
            if let Some(def) = anchored
                .block_slice(block_index)
                .last()
                .map(|&(_, def)| def)
                .or_else(|| boundary.block_slice(block_index).last().copied())
            {
                last_definitions[block_index] = u32::try_from(def)
                    .ok()
                    .filter(|&id| id != reaching::NO_LAST_DEFINITION)
                    .expect("definition index fits in u32");
            }
        }
        let blocks = &reuse.blocks;
        let entries = reaching::DefinitionEntries::compute_with(
            definitions.len(),
            &last_definitions,
            |block| {
                blocks[block]
                    .successors
                    .as_slice()
                    .iter()
                    .map(|&pos| pos as usize)
            },
        );
        fn union(parent: &mut [u32], left: usize, right: usize) {
            let left = find(parent, left);
            let right = find(parent, right);
            parent[left] = right as u32;
        }
        fn merge(parent: &mut [u32], state: &[u64]) -> Option<usize> {
            let mut members = reaching::members(state);
            let first = members.next()?;
            for other in members {
                union(parent, first, other);
            }
            Some(first)
        }
        let mut state = entries.scratch();
        for (block_index, block) in function.blocks.iter().enumerate() {
            let positions = &uses[block_index];
            let non_empty_lists = usize::from(!positions.unpinned.is_empty())
                + usize::from(!positions.pinned.is_empty())
                + usize::from(!positions.dedicated.is_empty());
            if non_empty_lists == 0 && !positions.end_of_block {
                continue;
            }
            sampled.clear();
            sampled.extend(
                positions
                    .unpinned
                    .iter()
                    .chain(&positions.pinned)
                    .chain(&positions.dedicated)
                    .copied(),
            );
            if non_empty_lists > 1 {
                sampled.sort_unstable();
                sampled.dedup();
            }
            entries.copy_into(block_index, &mut state);
            for &definition in boundary.block_slice(block_index) {
                reaching::replace(&mut state, definition);
            }
            let inst_len = block.instructions.len();
            let anchored_slice = anchored.block_slice(block_index);
            let mut anchor_pos = 0usize;
            for &index in &sampled {
                if index >= inst_len {
                    break;
                }
                while anchor_pos < anchored_slice.len() && anchored_slice[anchor_pos].0 < index {
                    reaching::replace(&mut state, anchored_slice[anchor_pos].1);
                    anchor_pos += 1;
                }
                window_uses.push(WindowUse {
                    block: block_index,
                    index,
                    window: merge(&mut parent, &state),
                    reload: positions.reload_index(
                        index,
                        shared_reload[block_index],
                        span_closes.block_slice(block_index),
                    ),
                });
                while anchor_pos < anchored_slice.len() && anchored_slice[anchor_pos].0 == index {
                    reaching::replace(&mut state, anchored_slice[anchor_pos].1);
                    anchor_pos += 1;
                }
            }
            if positions.end_of_block {
                let mut last_anchored = None;
                while anchor_pos < anchored_slice.len() && anchored_slice[anchor_pos].0 < inst_len {
                    last_anchored = Some(anchored_slice[anchor_pos].1);
                    anchor_pos += 1;
                }
                if let Some(def) = last_anchored {
                    reaching::replace(&mut state, def);
                }
                window_of_end[block_index] = merge(&mut parent, &state)
                    .map(|def| {
                        u32::try_from(def)
                            .ok()
                            .filter(|&slot| slot != NO_WINDOW)
                            .expect("definition index fits in u32")
                    })
                    .unwrap_or(NO_WINDOW);
            }
        }
        for usage in &mut window_uses {
            usage.window = usage.window.map(|definition| find(&mut parent, definition));
        }
        for mapped in &mut window_of_end {
            if *mapped != NO_WINDOW {
                *mapped = find(&mut parent, *mapped as usize) as u32;
            }
        }
    }
    // Build flat CSR definition lists per window (eliminating `Vec<Vec<usize>>`).
    let mut window_index: Vec<u32> = vec![NO_WINDOW; definitions.len()];
    let mut def_window: Vec<usize> = Vec::with_capacity(definitions.len());
    let mut window_def_counts: Vec<usize> = Vec::new();
    for definition in 0..definitions.len() {
        let root = find(&mut parent, definition);
        let window = if window_index[root] != NO_WINDOW {
            window_index[root] as usize
        } else {
            let w = window_def_counts.len();
            window_def_counts.push(0);
            window_index[root] = u32::try_from(w)
                .ok()
                .filter(|&slot| slot != NO_WINDOW)
                .expect("window index fits in u32");
            w
        };
        def_window.push(window);
        window_def_counts[window] += 1;
    }
    let windowless = window_def_counts.len();
    window_def_counts.push(0);
    let window_count = window_def_counts.len();

    let mut window_def_offsets = Vec::with_capacity(window_count + 1);
    let mut def_cursor = 0usize;
    for &count in &window_def_counts {
        window_def_offsets.push(def_cursor);
        def_cursor += count;
    }
    window_def_offsets.push(def_cursor);
    let mut window_def_items = vec![0usize; def_cursor];
    let mut def_write = window_def_offsets[..window_count].to_vec();
    for (definition, &window) in def_window.iter().enumerate() {
        let slot = def_write[window];
        window_def_items[slot] = definition;
        def_write[window] = slot + 1;
    }

    // Pre-bucket `window_uses` and `window_of_end` into flat CSR arrays per
    // window so per-window processing is O(W + U + B) instead of O(W * (U + B)).
    let resolve_window = |mapped: Option<usize>| -> usize {
        mapped
            .and_then(|root| window_index.get(root).copied())
            .filter(|&w| w != NO_WINDOW)
            .map(|w| w as usize)
            .unwrap_or(windowless)
    };
    let resolve_end_window =
        |mapped: u32| -> usize { resolve_window((mapped != NO_WINDOW).then_some(mapped as usize)) };
    let mut window_pos_counts = vec![0usize; window_count];
    for usage in &window_uses {
        window_pos_counts[resolve_window(usage.window)] += 1;
    }
    let mut window_pos_offsets = Vec::with_capacity(window_count + 1);
    let mut pos_cursor = 0usize;
    for &count in &window_pos_counts {
        window_pos_offsets.push(pos_cursor);
        pos_cursor += count;
    }
    window_pos_offsets.push(pos_cursor);
    let mut window_pos_items = vec![(0usize, 0usize, false); pos_cursor];
    let mut pos_write = window_pos_offsets[..window_count].to_vec();
    for usage in &window_uses {
        let member = resolve_window(usage.window);
        let slot = pos_write[member];
        window_pos_items[slot] = (usage.block, usage.index, usage.reload == usage.index);
        pos_write[member] = slot + 1;
    }

    let mut window_end_counts = vec![0usize; window_count];
    for (block_index, &mapped) in window_of_end.iter().enumerate() {
        if uses[block_index].end_of_block {
            window_end_counts[resolve_end_window(mapped)] += 1;
        }
    }
    let mut window_end_offsets = Vec::with_capacity(window_count + 1);
    let mut end_cursor = 0usize;
    for &count in &window_end_counts {
        window_end_offsets.push(end_cursor);
        end_cursor += count;
    }
    window_end_offsets.push(end_cursor);
    let mut window_end_blocks = vec![0usize; end_cursor];
    let mut end_write = window_end_offsets[..window_count].to_vec();
    for (block_index, &mapped) in window_of_end.iter().enumerate() {
        if uses[block_index].end_of_block {
            let member = resolve_end_window(mapped);
            let slot = end_write[member];
            window_end_blocks[slot] = block_index;
            end_write[member] = slot + 1;
        }
    }

    let mut assignment = Assignment {
        stores: vec![private; definitions.len()],
        block_loads: vec![BlockLoadRange::default(); block_count],
        load_instructions: Vec::with_capacity(window_uses.len()),
        declares_private: false,
        private,
        elided_instructions: Vec::new(),
        elided_stores: Vec::new(),
        binding_rewrites: Vec::new(),
    };
    let mut window_slot: Vec<LocalStorageSlotId> = vec![private; window_count];
    if !reuse.candidate_slots.is_empty() && !reuse.inst_effect_bits_ready {
        fill_inst_effect_bits(function, &mut reuse.inst_effect_bits);
        reuse.inst_effect_bits_ready = true;
    }
    let block_positions = &reuse.block_positions;
    let blocks = &mut reuse.blocks;
    let candidate_slots = &mut reuse.candidate_slots;
    let raw_slots = &mut reuse.raw_slots;
    let scratch = &mut reuse.scratch;
    let load_marks = &mut reuse.load_marks;
    let effect_bits: &[InstEffectWord] = if reuse.inst_effect_bits_ready {
        &reuse.inst_effect_bits
    } else {
        &[]
    };
    let summary = &mut reuse.summary;
    let scratch_indices = &mut reuse.scratch_indices;
    let affinity_slot_indices = &mut reuse.affinity_slot_indices;
    let next_affinity_stamp = &mut reuse.next_affinity_stamp;
    let is_excluded_slot = |slot: LocalStorageSlotId| match slot {
        LocalStorageSlotId::Spill { register } => excluded_spill_registers.contains(register.0),
        LocalStorageSlotId::InvocationResult { .. }
        | LocalStorageSlotId::InvocationArgument { .. }
        | LocalStorageSlotId::StructuralParameter { .. }
        | LocalStorageSlotId::StructuralBlockParameter { .. }
        | LocalStorageSlotId::Structural { .. }
        | LocalStorageSlotId::StructuralCallArgument { .. }
        | LocalStorageSlotId::EdgeSnapshot { .. }
        | LocalStorageSlotId::Boundary { .. }
        | LocalStorageSlotId::BoundaryResult { .. }
        | LocalStorageSlotId::Inlined { .. }
        | LocalStorageSlotId::WideScalar { .. }
        | LocalStorageSlotId::WideScratch { .. } => true,
    };
    // Lazily compute header reachability once per `victim` if any window finds a
    // backward spill-load chain for a `BlockParameter` victim.
    let mut header_reachable_state: Option<Option<Vec<bool>>> = None;

    for window in 0..window_count {
        let window_definitions =
            &window_def_items[window_def_offsets[window]..window_def_offsets[window + 1]];
        let window_positions =
            &window_pos_items[window_pos_offsets[window]..window_pos_offsets[window + 1]];
        let window_ends =
            &window_end_blocks[window_end_offsets[window]..window_end_offsets[window + 1]];

        load_marks.rebuild(blocks, window_positions, window_ends);
        let has_loads = load_marks.has_any_loads();
        if window_definitions.is_empty() && !has_loads {
            window_slot[window] = private;
            continue;
        }
        let mut chosen = None;
        if !candidate_slots.is_empty() {
            let classified =
                raw_slots.get_or_insert_with(|| RawCandidateSlots::scan(function, candidate_slots));
            summarize_window(
                &WindowSummaryInputs {
                    function,
                    boundary: &boundary,
                    anchored: &anchored,
                    def_blocks: &def_blocks,
                    window_definitions,
                    load_marks,
                },
                blocks,
                scratch_indices,
                summary,
            );
            // Prefer existing spill slots connected to this window by a
            // direct or 1..=2 copy-chain spill transfer (`victim -> Copy* -> Store64(target)`
            // or `Load64Frame(src) -> Copy* -> definition`) so both values
            // coalesce into one slot and redundant same-slot copies can be elided.
            // For block parameters, try loop back-edge definitions (blocks
            // reachable from the parameter's defining header) before cold
            // entry-edge definitions so hot loop iterations avoid spill copies.
            affinity_slot_indices.clear();
            scratch_indices.clear();
            if *next_affinity_stamp >= u32::MAX - 2 {
                for entry in candidate_slots.iter_mut() {
                    entry.affinity_stamp = 0;
                }
                *next_affinity_stamp = 0;
            }
            let hot_affinity_stamp = *next_affinity_stamp + 1;
            let cold_affinity_stamp = *next_affinity_stamp + 2;
            *next_affinity_stamp += 2;
            for &def_idx in window_definitions {
                let definition = &definitions[def_idx];
                if let StoragePosition::AfterInstruction(def_id) = definition.position
                    && let Some(chain) = find_backward_spill_load_chain(&BackwardLoadChainInputs {
                        function,
                        block_index: definition.block_index,
                        def_id,
                        def_reg: definition.register,
                        victim,
                        definitions,
                        def_idx,
                        dominance,
                        victim_dead_after_spill,
                        already_elided: &[],
                        protected_registers: &[],
                        effect_bits,
                    })
                    && !is_excluded_slot(chain.source_slot)
                    && let Some(slot_idx) = classified.slot_index(chain.source_slot)
                {
                    let header_reachable = header_reachable_state.get_or_insert_with(|| {
                        function
                            .virtual_register(victim)
                            .and_then(|reg| match reg.origin {
                                selected_instructions::VirtualRegisterOrigin::BlockParameter {
                                    block: header_id,
                                    ..
                                } => {
                                    let &header_pos = block_positions.get(header_id.0 as usize)?;
                                    if header_pos == u32::MAX {
                                        return None;
                                    }
                                    let mut seen = vec![false; block_count];
                                    let mut queue = std::collections::VecDeque::new();
                                    seen[header_pos as usize] = true;
                                    queue.push_back(header_pos as usize);
                                    while let Some(b) = queue.pop_front() {
                                        for &next in blocks[b].successors.as_slice() {
                                            let next = next as usize;
                                            if !seen[next] {
                                                seen[next] = true;
                                                queue.push_back(next);
                                            }
                                        }
                                    }
                                    Some(seen)
                                }
                                selected_instructions::VirtualRegisterOrigin::ActivationOwner | selected_instructions::VirtualRegisterOrigin::InstructionScratch { .. } | selected_instructions::VirtualRegisterOrigin::StructuralObservation { .. } | selected_instructions::VirtualRegisterOrigin::ScalarAbiAddress { .. } | selected_instructions::VirtualRegisterOrigin::SpillAddress { .. } | selected_instructions::VirtualRegisterOrigin::StructuralParameter { .. } | selected_instructions::VirtualRegisterOrigin::AbiTransport { .. } | selected_instructions::VirtualRegisterOrigin::EntryParameter { .. } | selected_instructions::VirtualRegisterOrigin::InstructionResult { .. } => None,
                            })
                    });
                    let is_hot = header_reachable
                        .as_ref()
                        .is_none_or(|seen| seen[definition.block_index]);
                    if is_hot {
                        if candidate_slots[slot_idx].affinity_stamp != hot_affinity_stamp {
                            candidate_slots[slot_idx].affinity_stamp = hot_affinity_stamp;
                            affinity_slot_indices.push(slot_idx);
                        }
                    } else if candidate_slots[slot_idx].affinity_stamp != hot_affinity_stamp
                        && candidate_slots[slot_idx].affinity_stamp != cold_affinity_stamp
                    {
                        candidate_slots[slot_idx].affinity_stamp = cold_affinity_stamp;
                        scratch_indices.push(slot_idx);
                    }
                }
            }
            for &(block_index, index, _) in window_positions {
                if let Some(chain) = find_forward_spill_store_chain(
                    function,
                    block_index,
                    index,
                    victim,
                    effect_bits,
                ) && !is_excluded_slot(chain.target_slot)
                    && let Some(slot_idx) = classified.slot_index(chain.target_slot)
                    && candidate_slots[slot_idx].affinity_stamp != hot_affinity_stamp
                {
                    candidate_slots[slot_idx].affinity_stamp = hot_affinity_stamp;
                    affinity_slot_indices.push(slot_idx);
                }
            }
            for slot_idx in scratch_indices.drain(..) {
                if candidate_slots[slot_idx].affinity_stamp != hot_affinity_stamp {
                    candidate_slots[slot_idx].affinity_stamp = hot_affinity_stamp;
                    affinity_slot_indices.push(slot_idx);
                }
            }
            for &slot_idx in affinity_slot_indices.iter() {
                if let Some(accesses) = classified.get(slot_idx)
                    && shareable(accesses, summary, load_marks, blocks, scratch)
                {
                    chosen = Some(candidate_slots[slot_idx].slot);
                    break;
                }
            }
            if chosen.is_none() {
                for (slot_idx, entry) in candidate_slots.iter().enumerate() {
                    if entry.affinity_stamp == hot_affinity_stamp || is_excluded_slot(entry.slot) {
                        continue;
                    }
                    let Some(accesses) = classified.get(slot_idx) else {
                        continue;
                    };
                    if shareable(accesses, summary, load_marks, blocks, scratch) {
                        chosen = Some(entry.slot);
                        break;
                    }
                }
            }
        }
        let chosen = match chosen {
            Some(slot) => slot,
            None => {
                assignment.declares_private = true;
                private
            }
        };
        window_slot[window] = chosen;
    }
    for (definition, store) in assignment.stores.iter_mut().enumerate() {
        let root = find(&mut parent, definition);
        let window = resolve_window(Some(root));
        *store = window_slot[window];
    }
    let mut current_block: Option<usize> = None;
    for usage in &window_uses {
        let block = usage.block;
        let index = usage.index;
        let slot = window_slot[resolve_window(usage.window)];
        let range = &mut assignment.block_loads[block];
        if current_block != Some(block) {
            debug_assert!(current_block.is_none_or(|prev| prev < block));
            let start = assignment.load_instructions.len() as u32;
            range.start = start;
            range.end = start;
            current_block = Some(block);
        }
        if range.end > range.start {
            let last = &mut assignment.load_instructions[(range.end - 1) as usize];
            if last.0 == index {
                last.1 = slot;
                continue;
            }
        }
        assignment.load_instructions.push((index, slot));
        range.end = assignment.load_instructions.len() as u32;
    }
    for (block_index, &mapped) in window_of_end.iter().enumerate() {
        if uses[block_index].end_of_block {
            let window = resolve_end_window(mapped);
            assignment.block_loads[block_index].end_of_block = Some(window_slot[window]);
        }
    }
    if let Some(classified) = raw_slots.as_mut() {
        let has_settlements = !function.boundary_settlements.is_empty();
        if has_settlements && !reuse.settlement_blocks_ready {
            for slot in blocks.iter_mut() {
                slot.has_settlement = false;
            }
            for settlement in &function.boundary_settlements {
                if let Some(block_index) = function.block_index(settlement.block) {
                    blocks[block_index].has_settlement = true;
                }
            }
            reuse.settlement_blocks_ready = true;
        }
        let elision_origin_index = reuse.origin_index.take();
        let elision_context = SameSlotElisionContext {
            function,
            victim,
            definitions,
            anchored: &anchored,
            shared_reload,
            span_closes,
            window_uses: &window_uses,
            dominance,
            victim_dead_after_spill,
            effect_bits,
            blocks,
            has_settlements,
            origin_index_table: elision_origin_index,
        };
        let next_origin = plan_same_slot_elisions(elision_context, classified, &mut assignment);
        reuse.origin_index = next_origin;
    }
    assignment
}

fn find(parent: &mut [u32], member: usize) -> usize {
    let mut root = member;
    while parent[root] as usize != root {
        root = parent[root] as usize;
    }
    let root_u32 = root as u32;
    let mut next = member;
    while parent[next] as usize != next {
        let up = parent[next] as usize;
        parent[next] = root_u32;
        next = up;
    }
    root
}

struct RawCandidateSlot {
    access_range: (u32, u32),
    invalid: bool,
    finalized: Option<CandidateAccesses>,
}

struct RawCandidateSlots {
    slot_lookup: Vec<u32>,
    slots: Vec<RawCandidateSlot>,
    access_items: Vec<(usize, usize, Event)>,
}

#[derive(Clone, Copy)]
struct ForwardStoreChain {
    target_slot: LocalStorageSlotId,
    store_pos: usize,
    chain_ids: [SelectedInstructionId; 3],
    chain_len: u8,
    dead_regs: [VirtualRegisterId; 2],
    dead_len: u8,
    binding_rewrite: Option<(VirtualRegisterId, VirtualRegisterId)>,
}

impl ForwardStoreChain {
    #[inline]
    fn chain_ids(&self) -> &[SelectedInstructionId] {
        &self.chain_ids[..self.chain_len as usize]
    }

    #[inline]
    fn dead_regs(&self) -> &[VirtualRegisterId] {
        &self.dead_regs[..self.dead_len as usize]
    }
}

#[derive(Clone, Copy)]
struct BackwardLoadChain {
    source_slot: LocalStorageSlotId,
    load_pos: usize,
    def_pos: usize,
    dead_ids: [SelectedInstructionId; 3],
    dead_regs: [VirtualRegisterId; 3],
    dead_len: u8,
    binding_rewrite: Option<(VirtualRegisterId, VirtualRegisterId, VirtualRegisterId)>,
}

impl BackwardLoadChain {
    #[inline]
    fn dead_ids(&self) -> &[SelectedInstructionId] {
        &self.dead_ids[..self.dead_len as usize]
    }

    #[inline]
    fn dead_regs(&self) -> &[VirtualRegisterId] {
        &self.dead_regs[..self.dead_len as usize]
    }
}
