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

    pub(crate) fn record_use(
        &mut self,
        instruction_index: usize,
        fixed_view: bool,
        flexible: &mut bool,
    ) {
        let recorded = if fixed_view {
            &mut self.pinned
        } else {
            *flexible = true;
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
    pub loads: Vec<BlockLoads>,          // Indexed by block (empty when every load uses `private`).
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

#[derive(Debug, Default)]
pub(crate) struct BlockLoads {
    pub instructions: Vec<(usize, LocalStorageSlotId)>,
    pub end_of_block: Option<LocalStorageSlotId>,
}

impl Assignment {
    pub(crate) fn store_slot(&self, definition: usize) -> LocalStorageSlotId {
        self.stores[definition]
    }

    pub(crate) fn load_slot(&self, block: usize, index: usize) -> LocalStorageSlotId {
        self.loads
            .get(block)
            .and_then(|loads| {
                loads
                    .instructions
                    .binary_search_by_key(&index, |&(inst_idx, _)| inst_idx)
                    .ok()
                    .map(|pos| loads.instructions[pos].1)
            })
            .unwrap_or(self.private)
    }

    pub(crate) fn end_of_block_slot(&self, block: usize) -> LocalStorageSlotId {
        self.loads
            .get(block)
            .and_then(|loads| loads.end_of_block)
            .unwrap_or(self.private)
    }
}

const EXISTING: u8 = 1;
const NEW: u8 = 2;

#[derive(Debug, Clone, Copy)]
enum Event {
    ExistingStore,
    ExistingLoad,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum StorePosition {
    Boundary,
    Instruction(usize),
}

struct CandidateAccesses {
    flat_accesses: Vec<(usize, Event)>,
    block_spans: Vec<(usize, u32, u32)>,
    terminal_load_blocks: Vec<usize>,
    store_blocks: Vec<(usize, usize)>,
    load_blocks: Vec<usize>,
    needs_entry_clean_blocks: Vec<usize>,
    is_entry_insensitive: bool,
}

impl CandidateAccesses {
    #[inline]
    fn block_accesses(&self, block_index: usize) -> &[(usize, Event)] {
        match self
            .block_spans
            .binary_search_by_key(&block_index, |&(b, _, _)| b)
        {
            Ok(pos) => {
                let (_, start, end) = self.block_spans[pos];
                &self.flat_accesses[start as usize..end as usize]
            }
            Err(_) => &[],
        }
    }

    #[inline]
    fn has_terminal_load(&self, block_index: usize) -> bool {
        self.terminal_load_blocks
            .binary_search(&block_index)
            .is_ok()
    }

    #[inline]
    fn needs_entry_clean(&self, block_index: usize) -> bool {
        !self.needs_entry_clean_blocks.is_empty()
            && self
                .needs_entry_clean_blocks
                .binary_search(&block_index)
                .is_ok()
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

struct BlockLoadMarks {
    ranges: Vec<(u32, u32)>,
    items: Vec<usize>,
    scratch_pairs: Vec<(usize, usize)>,
}

impl BlockLoadMarks {
    fn new(block_count: usize) -> Self {
        Self {
            ranges: vec![(0, 0); block_count],
            items: Vec::new(),
            scratch_pairs: Vec::new(),
        }
    }

    fn rebuild(
        &mut self,
        window_positions: &[(usize, usize, bool)],
        touched_load_blocks: &mut Vec<usize>,
    ) {
        for block_index in touched_load_blocks.drain(..) {
            self.ranges[block_index] = (0, 0);
        }
        self.items.clear();
        self.scratch_pairs.clear();
        for &(block_index, index, is_emitted) in window_positions {
            if is_emitted {
                self.scratch_pairs.push((block_index, index));
            }
        }
        if self.scratch_pairs.len() > 1 {
            self.scratch_pairs.sort_unstable();
            self.scratch_pairs.dedup();
        }
        let mut cursor = 0usize;
        while cursor < self.scratch_pairs.len() {
            let block_index = self.scratch_pairs[cursor].0;
            let start = self.items.len() as u32;
            while cursor < self.scratch_pairs.len() && self.scratch_pairs[cursor].0 == block_index {
                self.items.push(self.scratch_pairs[cursor].1);
                cursor += 1;
            }
            let end = self.items.len() as u32;
            self.ranges[block_index] = (start, end);
            touched_load_blocks.push(block_index);
        }
    }

    #[inline]
    fn block_slice(&self, block_index: usize) -> &[usize] {
        let (start, end) = self.ranges[block_index];
        if start == end {
            &[]
        } else {
            &self.items[start as usize..end as usize]
        }
    }
}

struct WindowSummary {
    boundary_store: Vec<bool>,
    anchored_store_ranges: Vec<(u32, u32)>,
    anchored_store_items: Vec<usize>,
    last_store: Vec<Option<StorePosition>>,
    has_loads: Vec<bool>,
    needs_entry_new: Vec<bool>,
    store_blocks: Vec<usize>,
    load_blocks: Vec<usize>,
    active_blocks: Vec<usize>,
    is_entry_insensitive: bool,
}

impl WindowSummary {
    fn new(block_count: usize) -> Self {
        Self {
            boundary_store: vec![false; block_count],
            anchored_store_ranges: vec![(0, 0); block_count],
            anchored_store_items: Vec::new(),
            last_store: vec![None; block_count],
            has_loads: vec![false; block_count],
            needs_entry_new: vec![false; block_count],
            store_blocks: Vec::new(),
            load_blocks: Vec::new(),
            active_blocks: Vec::new(),
            is_entry_insensitive: true,
        }
    }

    #[inline]
    fn anchored_stores_of(&self, block_index: usize) -> &[usize] {
        let (start, end) = self.anchored_store_ranges[block_index];
        if start == end {
            &[]
        } else {
            &self.anchored_store_items[start as usize..end as usize]
        }
    }

    fn reset(&mut self) {
        for &b in &self.active_blocks {
            self.boundary_store[b] = false;
            self.anchored_store_ranges[b] = (0, 0);
            self.last_store[b] = None;
            self.has_loads[b] = false;
            self.needs_entry_new[b] = false;
        }
        self.anchored_store_items.clear();
        self.store_blocks.clear();
        self.load_blocks.clear();
        self.active_blocks.clear();
        self.is_entry_insensitive = true;
    }
}

// Packed per-block byte layout for `ShareableScratch::state`:
// bits 0..2 = entry state (`EXISTING` | `NEW`), bits 2..4 = exit state,
// bit 4 = has explicit exit store, bit 5 = queued in `pending`, bit 6 = recorded in `touched`.
const SCRATCH_ENTRY_MASK: u8 = 0x03;
const SCRATCH_EXIT_SHIFT: u8 = 2;
const SCRATCH_EXIT_MASK: u8 = 0x0C;
const SCRATCH_HAS_EXIT: u8 = 0x10;
const SCRATCH_QUEUED: u8 = 0x20;
const SCRATCH_DIRTY: u8 = 0x40;

struct ShareableScratch {
    state: Vec<u8>,
    touched: Vec<u32>,
    pending: std::collections::VecDeque<u32>,
}

impl ShareableScratch {
    fn new(block_count: usize) -> Self {
        Self {
            state: vec![0; block_count],
            touched: Vec::new(),
            pending: std::collections::VecDeque::with_capacity(block_count.min(64)),
        }
    }

    #[inline]
    fn mark_touched(&mut self, block: usize) {
        if (self.state[block] & SCRATCH_DIRTY) == 0 {
            self.state[block] |= SCRATCH_DIRTY;
            self.touched.push(block as u32);
        }
    }

    #[inline]
    fn set_exit_and_queue(&mut self, block: usize, exit: u8) {
        self.mark_touched(block);
        let s = &mut self.state[block];
        *s = (*s & !SCRATCH_EXIT_MASK) | ((exit & 0x03) << SCRATCH_EXIT_SHIFT) | SCRATCH_HAS_EXIT;
        if (*s & SCRATCH_QUEUED) == 0 {
            *s |= SCRATCH_QUEUED;
            self.pending.push_back(block as u32);
        }
    }

    #[inline]
    fn entry(&self, block: usize) -> u8 {
        self.state[block] & SCRATCH_ENTRY_MASK
    }

    #[inline]
    fn exit_or_entry(&self, block: usize) -> u8 {
        let s = self.state[block];
        if (s & SCRATCH_HAS_EXIT) != 0 {
            (s & SCRATCH_EXIT_MASK) >> SCRATCH_EXIT_SHIFT
        } else {
            s & SCRATCH_ENTRY_MASK
        }
    }

    fn reset(&mut self) {
        self.pending.clear();
        for b in self.touched.drain(..) {
            self.state[b as usize] = 0;
        }
    }
}

struct WindowUse {
    block: usize,
    index: usize,
    window: Option<usize>,
    reload: usize,
}

/// Reusable per-function scratch for `slot::assign` across batched spills in a
/// single recovery round.
///
/// `block_positions` and `successors` depend only on CFG edges (invariant across
/// the entire function recovery loop). `all_candidate_slots` and `raw_slots`
/// depend only on the immutable `Arc<SelectedFunction>` snapshot and are reused
/// across every spill in the same batch until a rewrite changes the `Arc`.
#[derive(Default)]
pub(crate) struct BatchSlotReuseScratch {
    snapshot_function: Option<std::sync::Arc<SelectedFunction>>,
    block_positions: Vec<u32>,
    successors: Vec<BlockSuccessors>,
    all_candidate_slots: Vec<LocalStorageSlotId>,
    raw_slots: Option<RawCandidateSlots>,
    scratch: Option<ShareableScratch>,
    load_marks: Option<BlockLoadMarks>,
    touched_load_blocks: Vec<usize>,
    end_marks: Vec<bool>,
    touched_end_blocks: Vec<usize>,
    summary: Option<WindowSummary>,
    summary_blocks: Vec<usize>,
    affinity_slot_indices: Vec<usize>,
    cold_def_affinity_indices: Vec<usize>,
    affinity_stamp: Vec<u32>,
    next_affinity_stamp: u32,
    pub(super) reload_span_snapshot: Option<super::derivation::ReloadSpanSnapshot>,
    pub(super) call_boundary_snapshot: Option<super::derivation::CallBoundarySnapshot>,
    origin_index: Option<selected_instructions::compaction::OriginInstructionIndex>,
    settlement_blocks: Option<Vec<bool>>,
    inst_has_mem_access: Option<Vec<u64>>,
    inst_has_call: Option<Vec<u64>>,
}

#[inline]
fn inst_bit_contains(bits: &[u64], id: SelectedInstructionId) -> bool {
    let idx = id.0 as usize;
    bits.get(idx >> 6)
        .is_some_and(|&word| (word & (1u64 << (idx & 63))) != 0)
}

fn build_inst_mem_and_call_bits(function: &SelectedFunction) -> (Vec<u64>, Vec<u64>) {
    let mut mem_bits = Vec::new();
    for access in &function.memory_accesses {
        let idx = access.instruction.0 as usize;
        let word = idx >> 6;
        if word >= mem_bits.len() {
            mem_bits.resize(word + 1, 0u64);
        }
        mem_bits[word] |= 1u64 << (idx & 63);
    }
    let mut call_bits = Vec::new();
    for call in &function.calls {
        let idx = call.instruction.0 as usize;
        let word = idx >> 6;
        if word >= call_bits.len() {
            call_bits.resize(word + 1, 0u64);
        }
        call_bits[word] |= 1u64 << (idx & 63);
    }
    (mem_bits, call_bits)
}

impl BatchSlotReuseScratch {
    pub(crate) fn clear_for_next_function(&mut self) {
        self.snapshot_function = None;
        self.block_positions.clear();
        self.successors.clear();
        self.all_candidate_slots.clear();
        self.raw_slots = None;
        self.touched_load_blocks.clear();
        self.end_marks.clear();
        self.touched_end_blocks.clear();
        self.summary_blocks.clear();
        self.affinity_slot_indices.clear();
        self.cold_def_affinity_indices.clear();
        self.affinity_stamp.clear();
        self.next_affinity_stamp = 0;
        self.reload_span_snapshot = None;
        self.call_boundary_snapshot = None;
        self.origin_index = None;
        self.settlement_blocks = None;
        self.inst_has_mem_access = None;
        self.inst_has_call = None;
    }

    pub(super) fn prepare_snapshot_caches(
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
            self.all_candidate_slots.clear();
            self.raw_slots = None;
            self.reload_span_snapshot = None;
            self.call_boundary_snapshot = None;
            self.origin_index = None;
            self.settlement_blocks = None;
            self.inst_has_mem_access = None;
            self.inst_has_call = None;
            self.next_affinity_stamp = 0;
        }
    }

    fn prepare_for_function(
        &mut self,
        function: &SelectedFunction,
        function_arc: Option<&std::sync::Arc<SelectedFunction>>,
    ) {
        let block_count = function.blocks.len();
        if self.successors.len() != block_count {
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
            self.successors.clear();
            self.successors.reserve(block_count);
            for block in &function.blocks {
                let mut row = BlockSuccessors::default();
                for successor in super::control(&block.terminator).1.into_iter().flatten() {
                    if let Some(&pos) = self.block_positions.get(successor.block.0 as usize)
                        && pos != u32::MAX
                    {
                        row.push(pos);
                    }
                }
                self.successors.push(row);
            }
            self.scratch = Some(ShareableScratch::new(block_count));
            self.load_marks = Some(BlockLoadMarks::new(block_count));
            self.end_marks.clear();
            self.end_marks.resize(block_count, false);
            self.summary = Some(WindowSummary::new(block_count));
        }
        let snapshot_matches = function_arc.is_some_and(|arc| {
            self.snapshot_function
                .as_ref()
                .is_some_and(|existing| std::sync::Arc::ptr_eq(existing, arc))
        });
        if !snapshot_matches
            || (self.all_candidate_slots.is_empty()
                && !function.local_storage_slots.is_empty()
                && self.raw_slots.is_none())
        {
            if !snapshot_matches {
                self.reload_span_snapshot = None;
                self.call_boundary_snapshot = None;
                self.origin_index = None;
                self.settlement_blocks = None;
                self.inst_has_mem_access = None;
                self.inst_has_call = None;
            }
            self.snapshot_function = function_arc.map(std::sync::Arc::clone);
            self.all_candidate_slots.clear();
            let mut seen_candidate_registers = SmallU32Set::new();
            for slot in &function.local_storage_slots {
                if slot.byte_size == 8
                    && slot.alignment == 8
                    && let LocalStorageSlotId::Spill { register } = slot.id
                    && seen_candidate_registers.insert(register.0)
                {
                    self.all_candidate_slots.push(slot.id);
                }
            }
            self.raw_slots = None;
            self.affinity_stamp.clear();
            self.affinity_stamp
                .resize(self.all_candidate_slots.len(), 0);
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
        has_eligible_candidate = reuse.all_candidate_slots.iter().any(|slot| match *slot {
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
            loads: Vec::new(),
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
    let block_positions = &reuse.block_positions;
    let successors = &reuse.successors;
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
        let entries = reaching::DefinitionEntries::compute_with(
            definitions.len(),
            &last_definitions,
            |block| successors[block].as_slice().iter().map(|&pos| pos as usize),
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
        loads: (0..block_count).map(|_| BlockLoads::default()).collect(),
        declares_private: false,
        private,
        elided_instructions: Vec::new(),
        elided_stores: Vec::new(),
        binding_rewrites: Vec::new(),
    };
    let mut window_slot: Vec<LocalStorageSlotId> = vec![private; window_count];
    if !reuse.all_candidate_slots.is_empty()
        && (reuse.inst_has_mem_access.is_none() || reuse.inst_has_call.is_none())
    {
        let (mem, calls) = build_inst_mem_and_call_bits(function);
        reuse.inst_has_mem_access = Some(mem);
        reuse.inst_has_call = Some(calls);
    }
    let candidate_slots = &reuse.all_candidate_slots;
    let raw_slots = &mut reuse.raw_slots;
    let scratch = reuse.scratch.as_mut().expect("scratch prepared");
    let load_marks = reuse.load_marks.as_mut().expect("load_marks prepared");
    let touched_load_blocks = &mut reuse.touched_load_blocks;
    let end_marks = &mut reuse.end_marks;
    let touched_end_blocks = &mut reuse.touched_end_blocks;
    for b in touched_end_blocks.drain(..) {
        end_marks[b] = false;
    }
    let mem_bits = reuse.inst_has_mem_access.as_deref().unwrap_or(&[]);
    let call_bits = reuse.inst_has_call.as_deref().unwrap_or(&[]);
    let summary = reuse.summary.as_mut().expect("summary prepared");
    let summary_blocks = &mut reuse.summary_blocks;
    let affinity_slot_indices = &mut reuse.affinity_slot_indices;
    let cold_def_affinity_indices = &mut reuse.cold_def_affinity_indices;
    let affinity_stamp = &mut reuse.affinity_stamp;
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

        load_marks.rebuild(window_positions, touched_load_blocks);
        for b in touched_end_blocks.drain(..) {
            end_marks[b] = false;
        }
        for &block_index in window_ends {
            end_marks[block_index] = true;
            touched_end_blocks.push(block_index);
        }
        let has_loads = !touched_load_blocks.is_empty() || !touched_end_blocks.is_empty();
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
                    touched_load_blocks,
                    touched_end_blocks,
                    window_definitions,
                    load_marks,
                    end_marks,
                },
                summary_blocks,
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
            cold_def_affinity_indices.clear();
            if *next_affinity_stamp >= u32::MAX - 2 {
                affinity_stamp.fill(0);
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
                        mem_bits,
                        call_bits,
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
                                        for &next in successors[b].as_slice() {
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
                        if affinity_stamp[slot_idx] != hot_affinity_stamp {
                            affinity_stamp[slot_idx] = hot_affinity_stamp;
                            affinity_slot_indices.push(slot_idx);
                        }
                    } else if affinity_stamp[slot_idx] != hot_affinity_stamp
                        && affinity_stamp[slot_idx] != cold_affinity_stamp
                    {
                        affinity_stamp[slot_idx] = cold_affinity_stamp;
                        cold_def_affinity_indices.push(slot_idx);
                    }
                }
            }
            for &(block_index, index, _) in window_positions {
                if let Some(chain) = find_forward_spill_store_chain(
                    function,
                    block_index,
                    index,
                    victim,
                    mem_bits,
                    call_bits,
                ) && !is_excluded_slot(chain.target_slot)
                    && let Some(slot_idx) = classified.slot_index(chain.target_slot)
                    && affinity_stamp[slot_idx] != hot_affinity_stamp
                {
                    affinity_stamp[slot_idx] = hot_affinity_stamp;
                    affinity_slot_indices.push(slot_idx);
                }
            }
            for slot_idx in cold_def_affinity_indices.drain(..) {
                if affinity_stamp[slot_idx] != hot_affinity_stamp {
                    affinity_stamp[slot_idx] = hot_affinity_stamp;
                    affinity_slot_indices.push(slot_idx);
                }
            }
            for &slot_idx in affinity_slot_indices.iter() {
                if let Some(accesses) = classified.get(slot_idx)
                    && shareable(
                        accesses, summary, successors, load_marks, end_marks, scratch,
                    )
                {
                    chosen = Some(candidate_slots[slot_idx]);
                    break;
                }
            }
            if chosen.is_none() {
                for (slot_idx, &slot) in candidate_slots.iter().enumerate() {
                    if affinity_stamp[slot_idx] == hot_affinity_stamp || is_excluded_slot(slot) {
                        continue;
                    }
                    let Some(accesses) = classified.get(slot_idx) else {
                        continue;
                    };
                    if shareable(
                        accesses, summary, successors, load_marks, end_marks, scratch,
                    ) {
                        chosen = Some(slot);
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
    for usage in &window_uses {
        let index = usage.index;
        let slot = window_slot[resolve_window(usage.window)];
        let entries = &mut assignment.loads[usage.block].instructions;
        if let Some((last_idx, last_slot)) = entries.last_mut()
            && *last_idx == index
        {
            *last_slot = slot;
        } else {
            entries.push((index, slot));
        }
    }
    for (block_index, &mapped) in window_of_end.iter().enumerate() {
        if uses[block_index].end_of_block {
            let window = resolve_end_window(mapped);
            assignment.loads[block_index].end_of_block = Some(window_slot[window]);
        }
    }
    if let Some(classified) = raw_slots.as_mut() {
        let elision_origin_index = reuse.origin_index.take();
        let elision_settlement_blocks = reuse.settlement_blocks.take();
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
            mem_bits,
            call_bits,
            origin_index_cache: elision_origin_index,
            settlement_blocks_cache: elision_settlement_blocks,
        };
        let (next_origin, next_settlement) =
            plan_same_slot_elisions(elision_context, classified, &mut assignment);
        reuse.origin_index = next_origin;
        reuse.settlement_blocks = next_settlement;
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

struct WindowSummaryInputs<'a> {
    function: &'a SelectedFunction,
    boundary: &'a SparseBlockTable<usize>,
    anchored: &'a SparseBlockTable<(usize, usize)>,
    def_blocks: &'a [usize],
    touched_load_blocks: &'a [usize],
    touched_end_blocks: &'a [usize],
    window_definitions: &'a [usize],
    load_marks: &'a BlockLoadMarks,
    end_marks: &'a [bool],
}

fn summarize_window(
    inputs: &WindowSummaryInputs<'_>,
    summary_blocks: &mut Vec<usize>,
    summary: &mut WindowSummary,
) {
    let WindowSummaryInputs {
        function,
        boundary,
        anchored,
        def_blocks,
        touched_load_blocks,
        touched_end_blocks,
        window_definitions,
        load_marks,
        end_marks,
    } = *inputs;
    summary.reset();
    summary_blocks.clear();
    summary_blocks.extend_from_slice(def_blocks);
    summary_blocks.extend_from_slice(touched_load_blocks);
    summary_blocks.extend_from_slice(touched_end_blocks);
    summary_blocks.sort_unstable();
    summary_blocks.dedup();
    for &block_index in summary_blocks.iter() {
        let block = &function.blocks[block_index];
        let block_boundary = boundary.block_slice(block_index);
        let block_anchored = anchored.block_slice(block_index);
        let block_loads = load_marks.block_slice(block_index);
        let has_boundary = !block_boundary.is_empty()
            && block_boundary
                .iter()
                .any(|definition| window_definitions.binary_search(definition).is_ok());
        let block_has_loads = !block_loads.is_empty() || end_marks[block_index];
        if !has_boundary && block_anchored.is_empty() && !block_has_loads {
            continue;
        }
        summary.boundary_store[block_index] = has_boundary;
        let store_start = summary.anchored_store_items.len();
        let inst_len = block.instructions.len();
        for &(index, definition) in block_anchored {
            if index < inst_len
                && window_definitions.binary_search(&definition).is_ok()
                && (summary.anchored_store_items.len() == store_start
                    || summary.anchored_store_items.last() != Some(&index))
            {
                summary.anchored_store_items.push(index);
            }
        }
        let store_end = summary.anchored_store_items.len();
        if store_end > store_start {
            summary.anchored_store_ranges[block_index] = (store_start as u32, store_end as u32);
        }
        let block_stores = &summary.anchored_store_items[store_start..store_end];
        let block_last_store = block_stores
            .last()
            .copied()
            .map(StorePosition::Instruction)
            .or_else(|| has_boundary.then_some(StorePosition::Boundary));
        summary.last_store[block_index] = block_last_store;
        if block_last_store.is_some() {
            summary.store_blocks.push(block_index);
        }
        summary.has_loads[block_index] = block_has_loads;
        if block_has_loads {
            summary.load_blocks.push(block_index);
            if !has_boundary
                && !block_stores
                    .first()
                    .is_some_and(|&s_idx| block_loads.first().is_none_or(|&l_idx| s_idx < l_idx))
            {
                summary.needs_entry_new[block_index] = true;
                summary.is_entry_insensitive = false;
            }
        }
        if block_last_store.is_some() || block_has_loads {
            summary.active_blocks.push(block_index);
        }
    }
}

struct RawCandidateSlots {
    slot_lookup: Vec<u32>,
    invalid: Vec<bool>,
    access_offsets: Vec<usize>,
    access_items: Vec<(usize, usize, Event)>,
    terminal_load_offsets: Vec<usize>,
    terminal_load_items: Vec<usize>,
    finalized: Vec<Option<CandidateAccesses>>,
}

impl RawCandidateSlots {
    fn scan(function: &SelectedFunction, candidates: &[LocalStorageSlotId]) -> Self {
        let count = candidates.len();
        let block_count = function.blocks.len();
        if count == 0 {
            return Self {
                slot_lookup: Vec::new(),
                invalid: Vec::new(),
                access_offsets: Vec::new(),
                access_items: Vec::new(),
                terminal_load_offsets: Vec::new(),
                terminal_load_items: Vec::new(),
                finalized: Vec::new(),
            };
        }
        let max_spill_reg = candidates
            .iter()
            .filter_map(|slot| match slot {
                LocalStorageSlotId::Spill { register } => Some(register.0 as usize),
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
                | LocalStorageSlotId::WideScratch { .. } => None,
            })
            .max()
            .unwrap_or(0);
        let mut slot_lookup = vec![u32::MAX; max_spill_reg + 1];
        for (idx, &slot) in candidates.iter().enumerate() {
            if let LocalStorageSlotId::Spill { register } = slot {
                slot_lookup[register.0 as usize] = idx as u32;
            }
        }
        let lookup_slot = |slot: LocalStorageSlotId| -> Option<usize> {
            match slot {
                LocalStorageSlotId::Spill { register } => slot_lookup
                    .get(register.0 as usize)
                    .copied()
                    .filter(|&idx| idx != u32::MAX)
                    .map(|idx| idx as usize),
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
                | LocalStorageSlotId::WideScratch { .. } => None,
            }
        };

        let mut invalid = vec![false; count];
        let mut raw_accesses: Vec<(u32, usize, usize, Event)> = Vec::new();
        let mut raw_terminal_loads: Vec<(u32, usize)> = Vec::new();
        const NO_OWNER: u32 = u32::MAX;
        const MULTI_OWNER: u32 = u32::MAX - 1;
        let mut address_owner: Vec<u32> = Vec::new();
        let mut owner_bits: Vec<u64> = Vec::new();
        let mut first_owner_word = usize::MAX;

        let invalidate = |slot: LocalStorageSlotId, invalid: &mut [bool]| {
            if let Some(idx) = lookup_slot(slot) {
                invalid[idx] = true;
            }
        };

        for block_index in 0..block_count {
            let Some(summary) = function.blocks.block_slot_summary(block_index) else {
                continue;
            };
            for &event in &summary.events {
                match event {
                    selected_instructions::BlockSlotEvent::Store {
                        slot: target,
                        index,
                    } => {
                        if let Some(slot_idx) = lookup_slot(target)
                            && !invalid[slot_idx]
                        {
                            raw_accesses.push((
                                slot_idx as u32,
                                block_index,
                                index,
                                Event::ExistingStore,
                            ));
                        }
                    }
                    selected_instructions::BlockSlotEvent::Load {
                        slot: target,
                        index,
                    } => {
                        if let Some(slot_idx) = lookup_slot(target)
                            && !invalid[slot_idx]
                        {
                            if index == usize::MAX {
                                raw_terminal_loads.push((slot_idx as u32, block_index));
                            } else {
                                raw_accesses.push((
                                    slot_idx as u32,
                                    block_index,
                                    index,
                                    Event::ExistingLoad,
                                ));
                            }
                        }
                    }
                    selected_instructions::BlockSlotEvent::FrameAddress {
                        slot: target,
                        register,
                    } => {
                        let reg_idx = register.0 as usize;
                        if reg_idx >= address_owner.len() {
                            address_owner.resize(reg_idx + 1, NO_OWNER);
                        }
                        let entry = &mut address_owner[reg_idx];
                        if let Some(slot_idx) = lookup_slot(target)
                            && !invalid[slot_idx]
                        {
                            if *entry == NO_OWNER {
                                *entry = slot_idx as u32;
                                let word = reg_idx >> 6;
                                if word >= owner_bits.len() {
                                    owner_bits.resize(word + 1, 0);
                                }
                                owner_bits[word] |= 1u64 << (reg_idx & 63);
                                first_owner_word = first_owner_word.min(word);
                            } else if *entry != slot_idx as u32 {
                                if *entry < MULTI_OWNER {
                                    invalid[*entry as usize] = true;
                                }
                                invalid[slot_idx] = true;
                                *entry = MULTI_OWNER;
                            }
                        } else {
                            if *entry < MULTI_OWNER {
                                invalid[*entry as usize] = true;
                            }
                            *entry = MULTI_OWNER;
                        }
                    }
                    selected_instructions::BlockSlotEvent::Invalidate { slot: target } => {
                        invalidate(target, &mut invalid);
                    }
                }
            }
        }

        if first_owner_word != usize::MAX {
            let active_owner_bits = &owner_bits[first_owner_word..];
            for block_index in 0..block_count {
                let Some(summary) = function.blocks.block_slot_summary(block_index) else {
                    continue;
                };
                for &(word_idx, non_load_word) in summary.non_load_register_words() {
                    let w = word_idx as usize;
                    if w < first_owner_word {
                        continue;
                    }
                    let Some(&owner_word) = active_owner_bits.get(w - first_owner_word) else {
                        break;
                    };
                    let mut hit = non_load_word & owner_word;
                    while hit != 0 {
                        let bit = hit.trailing_zeros() as usize;
                        hit &= hit - 1;
                        let reg_idx = (w << 6) | bit;
                        let owner = address_owner[reg_idx];
                        if owner < MULTI_OWNER {
                            invalid[owner as usize] = true;
                        }
                    }
                }
                let has_owner_load =
                    summary
                        .loads_register_words()
                        .iter()
                        .any(|&(word_idx, load_w)| {
                            let w = word_idx as usize;
                            w >= first_owner_word
                                && active_owner_bits
                                    .get(w - first_owner_word)
                                    .is_some_and(|&owner_w| (load_w & owner_w) != 0)
                        });
                if !has_owner_load {
                    continue;
                }
                for &(reg, index) in &summary.loads {
                    let Some(&owner) = address_owner.get(reg.0 as usize) else {
                        continue;
                    };
                    if owner >= MULTI_OWNER {
                        continue;
                    };
                    let slot_idx = owner as usize;
                    if invalid[slot_idx] {
                        continue;
                    }
                    if index == usize::MAX {
                        raw_terminal_loads.push((slot_idx as u32, block_index));
                    } else {
                        raw_accesses.push((
                            slot_idx as u32,
                            block_index,
                            index,
                            Event::ExistingLoad,
                        ));
                    }
                }
            }
        }

        let mut access_counts = vec![0usize; count];
        for &(slot_u32, _, _, _) in &raw_accesses {
            let slot_idx = slot_u32 as usize;
            if !invalid[slot_idx] {
                access_counts[slot_idx] += 1;
            }
        }
        let mut access_offsets = Vec::with_capacity(count + 1);
        let mut access_cursor = 0usize;
        for &slot_count in &access_counts {
            access_offsets.push(access_cursor);
            access_cursor += slot_count;
        }
        access_offsets.push(access_cursor);
        let mut access_items = vec![(0usize, 0usize, Event::ExistingLoad); access_cursor];
        let mut access_write = access_offsets[..count].to_vec();
        for (slot_u32, block_index, index, event) in raw_accesses {
            let slot_idx = slot_u32 as usize;
            if !invalid[slot_idx] {
                let dst = access_write[slot_idx];
                access_items[dst] = (block_index, index, event);
                access_write[slot_idx] = dst + 1;
            }
        }

        let mut term_counts = vec![0usize; count];
        for &(slot_u32, _) in &raw_terminal_loads {
            let slot_idx = slot_u32 as usize;
            if !invalid[slot_idx] {
                term_counts[slot_idx] += 1;
            }
        }
        let mut terminal_load_offsets = Vec::with_capacity(count + 1);
        let mut term_cursor = 0usize;
        for &slot_count in &term_counts {
            terminal_load_offsets.push(term_cursor);
            term_cursor += slot_count;
        }
        terminal_load_offsets.push(term_cursor);
        let mut terminal_load_items = vec![0usize; term_cursor];
        let mut term_write = terminal_load_offsets[..count].to_vec();
        for (slot_u32, block_index) in raw_terminal_loads {
            let slot_idx = slot_u32 as usize;
            if !invalid[slot_idx] {
                let dst = term_write[slot_idx];
                terminal_load_items[dst] = block_index;
                term_write[slot_idx] = dst + 1;
            }
        }

        Self {
            slot_lookup,
            invalid,
            access_offsets,
            access_items,
            terminal_load_offsets,
            terminal_load_items,
            finalized: (0..count).map(|_| None).collect(),
        }
    }

    #[inline]
    fn slot_index(&self, slot: LocalStorageSlotId) -> Option<usize> {
        match slot {
            LocalStorageSlotId::Spill { register } => self
                .slot_lookup
                .get(register.0 as usize)
                .copied()
                .filter(|&idx| idx != u32::MAX)
                .map(|idx| idx as usize),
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
            | LocalStorageSlotId::WideScratch { .. } => None,
        }
    }

    fn get(&mut self, slot_idx: usize) -> Option<&CandidateAccesses> {
        if self.invalid[slot_idx] {
            return None;
        }
        if self.finalized[slot_idx].is_none() {
            let access_start = self.access_offsets[slot_idx];
            let access_end = self.access_offsets[slot_idx + 1];
            let raw_accesses = &mut self.access_items[access_start..access_end];
            if raw_accesses.len() > 1 {
                raw_accesses.sort_by_key(|&(block_index, idx, _)| (block_index, idx));
            }
            let term_start = self.terminal_load_offsets[slot_idx];
            let term_end = self.terminal_load_offsets[slot_idx + 1];
            let mut terminal_load_blocks = self.terminal_load_items[term_start..term_end].to_vec();
            if terminal_load_blocks.len() > 1 {
                terminal_load_blocks.sort_unstable();
                terminal_load_blocks.dedup();
            }
            let mut flat_accesses = Vec::with_capacity(raw_accesses.len());
            let mut block_spans = Vec::new();
            let mut store_blocks = Vec::new();
            let mut load_blocks = Vec::new();
            let mut needs_entry_clean_blocks = Vec::new();

            let mut is_entry_insensitive = true;

            let mut i = 0usize;
            let mut t_i = 0usize;
            while i < raw_accesses.len() {
                let block_index = raw_accesses[i].0;
                while t_i < terminal_load_blocks.len() && terminal_load_blocks[t_i] < block_index {
                    let b = terminal_load_blocks[t_i];
                    load_blocks.push(b);
                    needs_entry_clean_blocks.push(b);
                    is_entry_insensitive = false;
                    t_i += 1;
                }
                let term_load =
                    t_i < terminal_load_blocks.len() && terminal_load_blocks[t_i] == block_index;
                if term_load {
                    t_i += 1;
                }
                let start = flat_accesses.len() as u32;
                let mut last_store = None;
                let mut has_existing_load = false;
                while i < raw_accesses.len() && raw_accesses[i].0 == block_index {
                    let idx = raw_accesses[i].1;
                    let mut event = raw_accesses[i].2;
                    i += 1;
                    while i < raw_accesses.len()
                        && raw_accesses[i].0 == block_index
                        && raw_accesses[i].1 == idx
                    {
                        event = raw_accesses[i].2;
                        i += 1;
                    }
                    match event {
                        Event::ExistingStore => last_store = Some(idx),
                        Event::ExistingLoad => has_existing_load = true,
                    }
                    flat_accesses.push((idx, event));
                }
                let end = flat_accesses.len() as u32;
                block_spans.push((block_index, start, end));
                if let Some(s_idx) = last_store {
                    store_blocks.push((block_index, s_idx));
                }
                if term_load || has_existing_load {
                    load_blocks.push(block_index);
                    if !matches!(flat_accesses[start as usize].1, Event::ExistingStore) {
                        needs_entry_clean_blocks.push(block_index);
                        is_entry_insensitive = false;
                    }
                }
            }
            while t_i < terminal_load_blocks.len() {
                let b = terminal_load_blocks[t_i];
                load_blocks.push(b);
                needs_entry_clean_blocks.push(b);
                is_entry_insensitive = false;
                t_i += 1;
            }
            self.finalized[slot_idx] = Some(CandidateAccesses {
                flat_accesses,
                block_spans,
                terminal_load_blocks,
                store_blocks,
                load_blocks,
                needs_entry_clean_blocks,
                is_entry_insensitive,
            });
        }
        self.finalized[slot_idx].as_ref()
    }
}

#[derive(Clone, Copy, Default)]
struct BlockSuccessors {
    targets: [u32; 2],
    len: u8,
}

impl BlockSuccessors {
    #[inline]
    fn push(&mut self, target: u32) {
        self.targets[self.len as usize] = target;
        self.len += 1;
    }

    #[inline]
    fn as_slice(&self) -> &[u32] {
        &self.targets[..self.len as usize]
    }
}

fn shareable(
    candidate: &CandidateAccesses,
    window: &WindowSummary,
    successors: &[BlockSuccessors],
    load_marks: &BlockLoadMarks,
    end_marks: &[bool],
    scratch: &mut ShareableScratch,
) -> bool {
    let check_block = |block_index: usize, initial_state: u8| -> bool {
        let mut state = initial_state;
        if window.boundary_store[block_index] {
            state = NEW;
        }
        let loads = load_marks.block_slice(block_index);
        let cand = candidate.block_accesses(block_index);
        let stores = window.anchored_stores_of(block_index);
        let mut i_load = 0;
        let mut i_cand = 0;
        let mut i_store = 0;
        loop {
            let next_load = loads.get(i_load).copied().unwrap_or(usize::MAX);
            let next_store = stores.get(i_store).copied().unwrap_or(usize::MAX);
            let next_victim = next_load.min(next_store);
            if state == EXISTING && i_cand < cand.len() && cand[i_cand].0 < next_victim {
                if next_victim == usize::MAX {
                    i_cand = cand.len();
                } else {
                    i_cand += cand[i_cand..].partition_point(|&(idx, _)| idx < next_victim);
                }
            }
            let next_cand = cand.get(i_cand).map(|&(idx, _)| idx).unwrap_or(usize::MAX);
            let index = next_victim.min(next_cand);
            if index == usize::MAX {
                break;
            }
            if next_load == index {
                if state != NEW {
                    return false;
                }
                i_load += 1;
            }
            if next_cand == index {
                match cand[i_cand].1 {
                    Event::ExistingStore => state = EXISTING,
                    Event::ExistingLoad => {
                        if state & NEW != 0 {
                            return false;
                        }
                    }
                }
                i_cand += 1;
            }
            if next_store == index {
                state = NEW;
                i_store += 1;
            }
        }
        if end_marks[block_index] && state != NEW {
            return false;
        }
        if candidate.has_terminal_load(block_index) && state & NEW != 0 {
            return false;
        }
        true
    };

    if window.is_entry_insensitive && candidate.is_entry_insensitive {
        for &block_index in &window.active_blocks {
            if candidate.block_accesses(block_index).is_empty()
                && !candidate.has_terminal_load(block_index)
            {
                continue;
            }
            if !check_block(block_index, 0) {
                return false;
            }
        }
        return true;
    }

    // A block entry cannot simultaneously carry the victim's value (`NEW`) for
    // `window` and keep the slot clean (`EXISTING`) for `candidate`.
    if candidate
        .needs_entry_clean_blocks
        .iter()
        .any(|&block_index| window.needs_entry_new[block_index])
    {
        return false;
    }

    scratch.reset();
    for &block_index in &window.store_blocks {
        scratch.set_exit_and_queue(block_index, NEW);
    }
    for &(block_index, e_idx) in &candidate.store_blocks {
        let exit = match window.last_store[block_index] {
            Some(StorePosition::Instruction(w_idx)) => {
                if e_idx > w_idx {
                    EXISTING
                } else {
                    NEW
                }
            }
            Some(StorePosition::Boundary) | None => EXISTING,
        };
        scratch.set_exit_and_queue(block_index, exit);
    }
    while let Some(block_u32) = scratch.pending.pop_front() {
        let block = block_u32 as usize;
        scratch.state[block] &= !SCRATCH_QUEUED;
        let exit = scratch.exit_or_entry(block);
        for &destination_u32 in successors[block].as_slice() {
            let destination = destination_u32 as usize;
            let prev_state = scratch.state[destination];
            let prev_entry = prev_state & SCRATCH_ENTRY_MASK;
            let merged = prev_entry | exit;
            if merged == prev_entry {
                continue;
            }
            if (merged & EXISTING) != 0 && window.needs_entry_new[destination] {
                return false;
            }
            if (merged & NEW) != 0 && candidate.needs_entry_clean(destination) {
                return false;
            }
            scratch.mark_touched(destination);
            scratch.state[destination] =
                (scratch.state[destination] & !SCRATCH_ENTRY_MASK) | merged;
            if (scratch.state[destination] & (SCRATCH_HAS_EXIT | SCRATCH_QUEUED)) == 0 {
                scratch.state[destination] |= SCRATCH_QUEUED;
                scratch.pending.push_back(destination_u32);
            }
        }
    }
    for &block_index in &window.load_blocks {
        if !check_block(block_index, scratch.entry(block_index)) {
            return false;
        }
    }
    for &block_index in &candidate.load_blocks {
        if window.has_loads[block_index] {
            continue;
        }
        if !check_block(block_index, scratch.entry(block_index)) {
            return false;
        }
    }
    true
}

pub(crate) fn bits_transport<'source>(
    environment: &'source ValidatedTargetRegisterEnvironment,
    victim: &VirtualRegister,
    carrier_class: RegisterClassId,
) -> Result<BitsConversion<'source>, RuntimeSpillError> {
    let keys = environment.selected_keys_ref();
    let (to_key, from_key, to_kind, from_kind) = match victim.scalar_type {
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary32) => (
            keys.float32_to_bits,
            keys.bits_to_float32,
            SelectedInstructionKind::Float32ToBits,
            SelectedInstructionKind::BitsToFloat32,
        ),
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary64) => (
            keys.float64_to_bits,
            keys.bits_to_float64,
            SelectedInstructionKind::Float64ToBits,
            SelectedInstructionKind::BitsToFloat64,
        ),
        ScalarType::BooleanBits(_) | ScalarType::Integer(_) | ScalarType::Callable(_) => {
            return Err(RuntimeSpillError::UnsupportedValue);
        }
    };
    let to_bits = environment
        .constraint(to_key.ok_or(RuntimeSpillError::UnsupportedValue)?)
        .ok_or(RuntimeSpillError::UnsupportedValue)?;
    let from_bits = environment
        .constraint(from_key.ok_or(RuntimeSpillError::UnsupportedValue)?)
        .ok_or(RuntimeSpillError::UnsupportedValue)?;
    for (row, classes) in [
        (to_bits, [victim.class, carrier_class]),
        (from_bits, [carrier_class, victim.class]),
    ] {
        if row.operands.len() != 2 || !row.implicit_defs.is_empty() || !row.clobbers.is_empty() {
            return Err(RuntimeSpillError::UnsupportedValue);
        }
        for (ordinal, (operand, class)) in row.operands.iter().zip(classes).enumerate() {
            if usize::from(operand.operand) != ordinal
                || operand.access
                    != if ordinal == 0 {
                        RegisterOperandAccess::Use
                    } else {
                        RegisterOperandAccess::Def
                    }
                || operand.class != class
                || operand.fixed_view.is_some()
                || operand.tied_to.is_some()
                || operand.early_clobber
            {
                return Err(RuntimeSpillError::UnsupportedValue);
            }
        }
    }
    Ok(BitsConversion {
        to_bits,
        from_bits,
        to_kind,
        from_kind,
    })
}

pub(crate) fn entry_definitions(entry: usize, victim: &VirtualRegister) -> Vec<StorageDefinition> {
    vec![StorageDefinition {
        block_index: entry,
        position: StoragePosition::BlockStart,
        register: victim.id,
    }]
}

pub(crate) fn physical_definition(
    function: &SelectedFunction,
    argument: VirtualRegisterId,
) -> Result<(usize, &SelectedInstruction), RuntimeSpillError> {
    let mut definitions = function
        .blocks
        .iter()
        .enumerate()
        .filter_map(|(owner, block)| {
            let (start_idx, end_idx) = function
                .blocks
                .block_register_instruction_span(owner, argument)?;
            Some((owner, &block.instructions[start_idx..=end_idx]))
        })
        .flat_map(|(owner, instructions)| {
            instructions.iter().flat_map(move |candidate| {
                candidate
                    .operands
                    .iter()
                    .filter(move |operand| {
                        operand.virtual_register == argument
                            && operand.access != RegisterOperandAccess::Use
                    })
                    .map(move |_| (owner, candidate))
            })
        });
    let Some(definition) = definitions.next() else {
        return Err(RuntimeSpillError::UnsupportedValue);
    };
    if definitions.next().is_some() {
        return Err(RuntimeSpillError::UnsupportedUse);
    }
    Ok(definition)
}

struct ForwardStoreChain {
    target_slot: LocalStorageSlotId,
    store_pos: usize,
    chain_ids: Vec<SelectedInstructionId>,
    dead_regs: Vec<VirtualRegisterId>,
    binding_rewrite: Option<(VirtualRegisterId, VirtualRegisterId)>,
}

struct BackwardLoadChain {
    source_slot: LocalStorageSlotId,
    load_pos: usize,
    def_pos: usize,
    dead_ids: Vec<SelectedInstructionId>,
    dead_regs: Vec<VirtualRegisterId>,
    binding_rewrite: Option<(VirtualRegisterId, VirtualRegisterId, VirtualRegisterId)>,
}

fn is_pure_copy_instruction(
    inst: &SelectedInstruction,
    mem_bits: &[u64],
    call_bits: &[u64],
) -> Option<(VirtualRegisterId, VirtualRegisterId)> {
    if !matches!(
        inst.kind,
        SelectedInstructionKind::CopyI64
            | SelectedInstructionKind::CopyFloat64
            | SelectedInstructionKind::PackedCopy128Reg
            | SelectedInstructionKind::PackedCopy256Reg
            | SelectedInstructionKind::PackedCopy512Reg
    ) || !inst.implicit_uses.is_empty()
        || !inst.implicit_defs.is_empty()
        || !inst.clobbers.is_empty()
        || !inst.provenance.work.is_empty()
        || inst.provenance.has_any_obligations()
        || !inst.provenance.edges.is_empty()
        || inst_bit_contains(mem_bits, inst.id)
        || inst_bit_contains(call_bits, inst.id)
    {
        return None;
    }
    let [src_op, dst_op] = inst.operands.as_slice() else {
        return None;
    };
    if src_op.access != RegisterOperandAccess::Use
        || dst_op.access != RegisterOperandAccess::Def
        || dst_op.virtual_register == src_op.virtual_register
        || src_op.class != dst_op.class
        || src_op.fixed_view.is_some()
        || dst_op.fixed_view.is_some()
        || src_op.tied_to.is_some()
        || dst_op.tied_to.is_some()
        || src_op.early_clobber
        || dst_op.early_clobber
    {
        return None;
    }
    Some((src_op.virtual_register, dst_op.virtual_register))
}

pub(crate) fn is_compiler_spill_store64(
    inst: &SelectedInstruction,
) -> Option<(VirtualRegisterId, LocalStorageSlotId)> {
    if !inst.provenance.operations.is_empty()
        || !inst.provenance.edges.is_empty()
        || !inst.provenance.work.is_empty()
        || inst.provenance.has_any_obligations()
        || !inst.implicit_defs.is_empty()
    {
        return None;
    }
    let (SelectedInstructionKind::Store64 {
        slot:
            selected_instructions::FrameStorageSlotId::Local(target @ LocalStorageSlotId::Spill { .. }),
        byte_offset: 0,
    }
    | SelectedInstructionKind::StoreFloat64Frame {
        slot:
            selected_instructions::FrameStorageSlotId::Local(target @ LocalStorageSlotId::Spill { .. }),
        byte_offset: 0,
    }) = inst.kind
    else {
        return None;
    };
    let first = inst.operands.first()?;
    if first.access != RegisterOperandAccess::Use
        || !inst.operands[1..].iter().all(|op| {
            op.access == RegisterOperandAccess::Def && op.virtual_register != first.virtual_register
        })
    {
        return None;
    }
    Some((first.virtual_register, target))
}

fn is_compiler_spill_load64(
    inst: &SelectedInstruction,
) -> Option<(VirtualRegisterId, LocalStorageSlotId)> {
    if !inst.provenance.operations.is_empty()
        || !inst.provenance.edges.is_empty()
        || !inst.provenance.work.is_empty()
        || inst.provenance.has_any_obligations()
        || !inst.implicit_defs.is_empty()
    {
        return None;
    }
    let (SelectedInstructionKind::Load64Frame {
        slot:
            selected_instructions::FrameStorageSlotId::Local(source @ LocalStorageSlotId::Spill { .. }),
        byte_offset: 0,
    }
    | SelectedInstructionKind::LoadFloat64Frame {
        slot:
            selected_instructions::FrameStorageSlotId::Local(source @ LocalStorageSlotId::Spill { .. }),
        byte_offset: 0,
    }) = inst.kind
    else {
        return None;
    };
    let first = inst.operands.first()?;
    if first.access != RegisterOperandAccess::Def
        || !inst.operands[1..]
            .iter()
            .all(|op| op.access == RegisterOperandAccess::Def)
    {
        return None;
    }
    Some((first.virtual_register, source))
}

fn register_source_value(reg: &VirtualRegister) -> Option<semantic_vocabulary::ValueId> {
    match reg.origin {
        selected_instructions::VirtualRegisterOrigin::EntryParameter { source_value, .. }
        | selected_instructions::VirtualRegisterOrigin::BlockParameter { source_value, .. }
        | selected_instructions::VirtualRegisterOrigin::InstructionResult {
            source_value, ..
        } => Some(source_value),
        selected_instructions::VirtualRegisterOrigin::ActivationOwner
        | selected_instructions::VirtualRegisterOrigin::InstructionScratch { .. }
        | selected_instructions::VirtualRegisterOrigin::StructuralObservation { .. }
        | selected_instructions::VirtualRegisterOrigin::ScalarAbiAddress { .. }
        | selected_instructions::VirtualRegisterOrigin::SpillAddress { .. }
        | selected_instructions::VirtualRegisterOrigin::StructuralParameter { .. }
        | selected_instructions::VirtualRegisterOrigin::AbiTransport { .. } => None,
    }
}

fn register_is_dead_parameter(function: &SelectedFunction, parameter: VirtualRegisterId) -> bool {
    let Some(param_reg) = function.virtual_register(parameter) else {
        return false;
    };
    if !matches!(
        param_reg.origin,
        selected_instructions::VirtualRegisterOrigin::BlockParameter { .. }
    ) {
        return false;
    }
    for (block_index, block) in function.blocks.iter().enumerate() {
        if !function
            .blocks
            .block_references_register(block_index, parameter)
        {
            continue;
        }
        for inst in &block.instructions {
            if inst.operands.iter().any(|op| {
                op.virtual_register == parameter && op.access != RegisterOperandAccess::Def
            }) {
                return false;
            }
        }
        let (terminal, successors) = super::control(&block.terminator);
        if terminal
            .operands
            .iter()
            .any(|op| op.virtual_register == parameter)
        {
            return false;
        }
        for succ in successors.into_iter().flatten() {
            for binding in &succ.bindings {
                if matches!(
                    binding.transport,
                    selected_instructions::SelectedValueTransport::Registers { argument, .. }
                        if argument == parameter
                ) {
                    return false;
                }
            }
            for binding in &succ.structural_bindings {
                let uses_param = match binding.transport {
                    selected_instructions::SelectedStructuralTransport::WholeValue {
                        argument,
                        ..
                    } => argument == parameter,
                    selected_instructions::SelectedStructuralTransport::Address {
                        base: selected_instructions::SelectedAddressBase::Register(reg),
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        base: selected_instructions::SelectedAddressBase::Register(reg),
                        ..
                    } => reg == parameter,
                    selected_instructions::SelectedStructuralTransport::Unused
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::Address { .. } => false,
                };
                if uses_param {
                    return false;
                }
            }
            if let Some(case) = &succ.structural_case {
                if matches!(
                    case.source,
                    selected_instructions::SelectedCaseDispatchSource::Borrowed { pointer, .. }
                        if pointer == parameter
                ) {
                    return false;
                }
                for payload in &case.payloads {
                    if matches!(
                        payload.transport,
                        selected_instructions::SelectedCasePayloadTransport::Registers {
                            argument,
                            ..
                        } if argument == parameter
                    ) {
                        return false;
                    }
                }
            }
        }
    }
    true
}

fn terminator_non_binding_references(
    terminator: &selected_instructions::SelectedTerminator,
    reg: VirtualRegisterId,
) -> bool {
    let (terminal, successors) = super::control(terminator);
    if terminal
        .operands
        .iter()
        .any(|op| op.virtual_register == reg)
    {
        return true;
    }
    for succ in successors.into_iter().flatten() {
        for binding in &succ.structural_bindings {
            let uses_reg = match binding.transport {
                selected_instructions::SelectedStructuralTransport::WholeValue {
                    argument, ..
                } => argument == reg,
                selected_instructions::SelectedStructuralTransport::Address {
                    base: selected_instructions::SelectedAddressBase::Register(r),
                    ..
                }
                | selected_instructions::SelectedStructuralTransport::ScalarReference {
                    base: selected_instructions::SelectedAddressBase::Register(r),
                    ..
                } => r == reg,
                selected_instructions::SelectedStructuralTransport::Unused
                | selected_instructions::SelectedStructuralTransport::ScalarReference { .. }
                | selected_instructions::SelectedStructuralTransport::Address { .. } => false,
            };
            if uses_reg {
                return true;
            }
        }
        if let Some(case) = &succ.structural_case {
            if matches!(
                case.source,
                selected_instructions::SelectedCaseDispatchSource::Borrowed { pointer, .. }
                    if pointer == reg
            ) {
                return true;
            }
            for payload in &case.payloads {
                if matches!(
                    payload.transport,
                    selected_instructions::SelectedCasePayloadTransport::Registers {
                        argument,
                        parameter,
                    } if argument == reg || parameter == reg
                ) || matches!(
                    payload.transport,
                    selected_instructions::SelectedCasePayloadTransport::Unmaterialized {
                        parameter
                    } if parameter == reg
                ) {
                    return true;
                }
            }
        }
    }
    false
}

fn find_forward_spill_store_chain(
    function: &SelectedFunction,
    block_index: usize,
    use_pos: usize,
    victim: VirtualRegisterId,
    mem_bits: &[u64],
    call_bits: &[u64],
) -> Option<ForwardStoreChain> {
    let block = &function.blocks[block_index];
    let first_inst = block.instructions.get(use_pos)?;
    if let Some((val_reg, target_slot)) = is_compiler_spill_store64(first_inst)
        && val_reg == victim
        && !inst_bit_contains(mem_bits, first_inst.id)
    {
        return Some(ForwardStoreChain {
            target_slot,
            store_pos: use_pos,
            chain_ids: vec![first_inst.id],
            dead_regs: Vec::new(),
            binding_rewrite: None,
        });
    }
    let victim_reg = function.virtual_register(victim)?;
    let victim_source_value = register_source_value(victim_reg);
    let mut curr_pos = use_pos;
    let mut curr_reg = victim;
    let mut chain_ids = Vec::with_capacity(3);
    let mut dead_regs = Vec::with_capacity(2);
    for _step in 0..2 {
        let inst = block.instructions.get(curr_pos)?;
        let (src, dst) = is_pure_copy_instruction(inst, mem_bits, call_bits)?;
        if src != curr_reg || dst == victim {
            return None;
        }
        chain_ids.push(inst.id);
        dead_regs.push(dst);
        for other_block in 0..function.blocks.len() {
            if other_block != block_index
                && function.blocks.block_references_register(other_block, dst)
            {
                return None;
            }
        }
        if terminator_non_binding_references(&block.terminator, dst) {
            return None;
        }
        let mut binding_rewrite: Option<(VirtualRegisterId, VirtualRegisterId)> = None;
        for succ in super::control(&block.terminator).1.into_iter().flatten() {
            for binding in &succ.bindings {
                let selected_instructions::SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                else {
                    continue;
                };
                if parameter == dst {
                    return None;
                }
                if argument != dst {
                    continue;
                }
                if binding_rewrite.is_some() || !register_is_dead_parameter(function, parameter) {
                    return None;
                }
                let param_reg = function.virtual_register(parameter)?;
                if victim_source_value != Some(binding.semantic.argument)
                    || victim_reg.scalar_type != binding.semantic.scalar_type
                    || victim_reg.class != param_reg.class
                {
                    return None;
                }
                binding_rewrite = Some((dst, parameter));
            }
        }
        let mut next_use: Option<usize> = None;
        for (idx, candidate) in block.instructions.iter().enumerate() {
            if idx == curr_pos {
                continue;
            }
            let mut mentions_dst = false;
            for op in &candidate.operands {
                if op.virtual_register == dst {
                    if op.access != RegisterOperandAccess::Use {
                        return None;
                    }
                    mentions_dst = true;
                }
            }
            if mentions_dst {
                if idx <= curr_pos || next_use.is_some() {
                    return None;
                }
                next_use = Some(idx);
            }
        }
        let next_pos = next_use?;
        let next_inst = &block.instructions[next_pos];
        if let Some((val_reg, target_slot)) = is_compiler_spill_store64(next_inst)
            && val_reg == dst
            && !inst_bit_contains(mem_bits, next_inst.id)
        {
            chain_ids.push(next_inst.id);
            return Some(ForwardStoreChain {
                target_slot,
                store_pos: next_pos,
                chain_ids,
                dead_regs,
                binding_rewrite,
            });
        }
        if binding_rewrite.is_some() {
            return None;
        }
        curr_pos = next_pos;
        curr_reg = dst;
    }
    None
}

struct SurvivingBindingReplacementQuery<'a> {
    function: &'a SelectedFunction,
    dominance: &'a super::BlockDominance,
    target_block_index: usize,
    semantic_argument: semantic_vocabulary::ValueId,
    scalar_type: ScalarType,
    class: RegisterClassId,
    excluded_regs: &'a [VirtualRegisterId],
    excluded_insts: &'a [SelectedInstructionId],
    already_elided: &'a [(usize, SelectedInstructionId)],
}

fn find_surviving_binding_replacement(
    query: &SurvivingBindingReplacementQuery<'_>,
) -> Option<VirtualRegisterId> {
    let SurvivingBindingReplacementQuery {
        function,
        dominance,
        target_block_index,
        semantic_argument,
        scalar_type,
        class,
        excluded_regs,
        excluded_insts,
        already_elided,
    } = *query;
    for reg in &function.virtual_registers {
        if excluded_regs.contains(&reg.id) || reg.scalar_type != scalar_type || reg.class != class {
            continue;
        }
        match reg.origin {
            selected_instructions::VirtualRegisterOrigin::EntryParameter {
                source_value, ..
            } if source_value == semantic_argument
                && function
                    .block_index(function.entry_block)
                    .is_some_and(|entry| dominance.dominates(entry, target_block_index)) =>
            {
                return Some(reg.id);
            }
            selected_instructions::VirtualRegisterOrigin::BlockParameter {
                block,
                source_value,
                ..
            } if source_value == semantic_argument
                && function.block_index(block).is_some_and(|def_block| {
                    dominance.dominates(def_block, target_block_index)
                }) =>
            {
                return Some(reg.id);
            }
            selected_instructions::VirtualRegisterOrigin::InstructionResult {
                instruction,
                source_value,
            } if source_value == semantic_argument
                && !excluded_insts.contains(&instruction)
                && !already_elided.iter().any(|&(_, id)| id == instruction)
                && instruction_block(function, instruction).is_some_and(|def_block| {
                    dominance.dominates(def_block, target_block_index)
                        && (def_block != target_block_index
                            || super::control(&function.blocks[def_block].terminator).0.id
                                != instruction)
                }) =>
            {
                return Some(reg.id);
            }
            selected_instructions::VirtualRegisterOrigin::ActivationOwner
            | selected_instructions::VirtualRegisterOrigin::InstructionScratch { .. }
            | selected_instructions::VirtualRegisterOrigin::StructuralObservation { .. }
            | selected_instructions::VirtualRegisterOrigin::ScalarAbiAddress { .. }
            | selected_instructions::VirtualRegisterOrigin::SpillAddress { .. }
            | selected_instructions::VirtualRegisterOrigin::StructuralParameter { .. }
            | selected_instructions::VirtualRegisterOrigin::AbiTransport { .. }
            | selected_instructions::VirtualRegisterOrigin::EntryParameter { .. }
            | selected_instructions::VirtualRegisterOrigin::BlockParameter { .. }
            | selected_instructions::VirtualRegisterOrigin::InstructionResult { .. } => {}
        }
    }
    None
}

struct BackwardLoadChainInputs<'a> {
    function: &'a SelectedFunction,
    block_index: usize,
    def_id: SelectedInstructionId,
    def_reg: VirtualRegisterId,
    victim: VirtualRegisterId,
    definitions: &'a [StorageDefinition],
    def_idx: usize,
    dominance: &'a super::BlockDominance,
    victim_dead_after_spill: bool,
    already_elided: &'a [(usize, SelectedInstructionId)],
    protected_registers: &'a [VirtualRegisterId],
    mem_bits: &'a [u64],
    call_bits: &'a [u64],
}

fn find_backward_spill_load_chain(
    inputs: &BackwardLoadChainInputs<'_>,
) -> Option<BackwardLoadChain> {
    let BackwardLoadChainInputs {
        function,
        block_index,
        def_id,
        def_reg,
        victim,
        definitions,
        def_idx,
        dominance,
        victim_dead_after_spill,
        already_elided,
        protected_registers,
        mem_bits,
        call_bits,
    } = *inputs;
    let block = &function.blocks[block_index];
    let def_pos = function
        .blocks
        .instruction_index_in_block(block_index, def_id)?;
    let mut steps: Vec<(usize, SelectedInstructionId, VirtualRegisterId)> = Vec::with_capacity(3);
    let mut curr_pos = def_pos;
    let mut curr_reg = def_reg;
    let mut source_slot = None;
    let mut load_pos = 0usize;
    for _step in 0..3 {
        let inst = block.instructions.get(curr_pos)?;
        if let Some((dst, src)) = is_compiler_spill_load64(inst)
            && dst == curr_reg
            && !inst_bit_contains(mem_bits, inst.id)
        {
            steps.push((curr_pos, inst.id, curr_reg));
            source_slot = Some(src);
            load_pos = curr_pos;
            break;
        }
        if steps.len() == 2 {
            return None;
        }
        let (prev_reg, dst) = is_pure_copy_instruction(inst, mem_bits, call_bits)?;
        if dst != curr_reg {
            return None;
        }
        steps.push((curr_pos, inst.id, curr_reg));
        let (owner, prev_inst) = physical_definition(function, prev_reg).ok()?;
        if owner != block_index {
            return None;
        }
        let prev_pos = function
            .blocks
            .instruction_index_in_block(block_index, prev_inst.id)?;
        if prev_pos >= curr_pos {
            return None;
        }
        curr_pos = prev_pos;
        curr_reg = prev_reg;
    }
    let source_slot = source_slot?;
    let mut dead_ids = Vec::with_capacity(steps.len());
    let mut dead_regs = Vec::with_capacity(steps.len());
    let mut binding_rewrite = None;
    let step_regs: Vec<VirtualRegisterId> = steps.iter().map(|&(_, _, r)| r).collect();
    let step_insts: Vec<SelectedInstructionId> = steps.iter().map(|&(_, id, _)| id).collect();
    for (k, &(_pos, inst_id, reg)) in steps.iter().enumerate() {
        if reg == victim || protected_registers.contains(&reg) {
            break;
        }
        let shared_anchor = definitions.iter().enumerate().any(|(other_idx, other)| {
            other_idx != def_idx
                && other.block_index == block_index
                && matches!(
                    other.position,
                    StoragePosition::AfterInstruction(anchor)
                        | StoragePosition::AfterUseDef {
                            instruction: anchor,
                            ..
                        } if anchor == inst_id
                )
        });
        if shared_anchor {
            break;
        }
        let used_elsewhere = (0..function.blocks.len()).any(|other_block| {
            other_block != block_index
                && function.blocks.block_references_register(other_block, reg)
        });
        if used_elsewhere || terminator_non_binding_references(&block.terminator, reg) {
            break;
        }
        let allowed_consumer = (k > 0).then(|| steps[k - 1].1);
        let extra_inst_use = block.instructions.iter().any(|candidate| {
            candidate.id != inst_id
                && Some(candidate.id) != allowed_consumer
                && candidate
                    .operands
                    .iter()
                    .any(|op| op.virtual_register == reg)
        });
        if extra_inst_use {
            break;
        }
        let mut step_binding_ok = true;
        let mut step_rewrite = None;
        for succ in super::control(&block.terminator).1.into_iter().flatten() {
            for binding in &succ.bindings {
                let selected_instructions::SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                else {
                    continue;
                };
                if parameter == reg {
                    step_binding_ok = false;
                    break;
                }
                if argument != reg {
                    continue;
                }
                if !victim_dead_after_spill
                    || k != 0
                    || parameter != victim
                    || step_rewrite.is_some()
                {
                    step_binding_ok = false;
                    break;
                }
                let Some(param_reg) = function.virtual_register(victim) else {
                    step_binding_ok = false;
                    break;
                };
                let Some(replacement) =
                    find_surviving_binding_replacement(&SurvivingBindingReplacementQuery {
                        function,
                        dominance,
                        target_block_index: block_index,
                        semantic_argument: binding.semantic.argument,
                        scalar_type: binding.semantic.scalar_type,
                        class: param_reg.class,
                        excluded_regs: &step_regs,
                        excluded_insts: &step_insts,
                        already_elided,
                    })
                else {
                    step_binding_ok = false;
                    break;
                };
                step_rewrite = Some((reg, replacement, victim));
            }
            if !step_binding_ok {
                break;
            }
        }
        if !step_binding_ok {
            break;
        }
        if let Some(rewrite) = step_rewrite {
            binding_rewrite = Some(rewrite);
        }
        dead_ids.push(inst_id);
        dead_regs.push(reg);
    }
    Some(BackwardLoadChain {
        source_slot,
        load_pos,
        def_pos,
        dead_ids,
        dead_regs,
        binding_rewrite,
    })
}

fn is_instruction_private_scratch(
    function: &SelectedFunction,
    block_index: usize,
    instruction: SelectedInstructionId,
    register: VirtualRegisterId,
) -> bool {
    let Some(reg) = function.virtual_register(register) else {
        return false;
    };
    if !matches!(
        reg.origin,
        selected_instructions::VirtualRegisterOrigin::InstructionScratch {
            instruction: origin_inst,
            ..
        } if origin_inst == instruction
    ) {
        return false;
    }
    if (0..function.blocks.len()).any(|other_block| {
        other_block != block_index
            && function
                .blocks
                .block_references_register(other_block, register)
    }) {
        return false;
    }
    let block = &function.blocks[block_index];
    if block.instructions.iter().any(|candidate| {
        candidate.id != instruction
            && candidate
                .operands
                .iter()
                .any(|op| op.virtual_register == register)
    }) {
        return false;
    }
    !terminator_non_binding_references(&block.terminator, register)
        && !super::control(&block.terminator)
            .1
            .into_iter()
            .flatten()
            .any(|succ| {
                succ.bindings.iter().any(|binding| {
                    matches!(
                        binding.transport,
                        selected_instructions::SelectedValueTransport::Registers {
                            argument,
                            parameter,
                        } if argument == register || parameter == register
                    )
                })
            })
}

fn chain_has_protected_origin(
    function: &SelectedFunction,
    block_index: usize,
    origin_index: &selected_instructions::compaction::OriginInstructionIndex,
    inst_ids: &[SelectedInstructionId],
    dead_regs: &[VirtualRegisterId],
    victim: VirtualRegisterId,
    victim_rebound_at_block_start: bool,
) -> bool {
    inst_ids.iter().any(|&inst_id| {
        origin_index.has_matching(inst_id, |reg_id| {
            if dead_regs.contains(&reg_id) {
                return false;
            }
            if reg_id == victim && victim_rebound_at_block_start {
                return false;
            }
            !is_instruction_private_scratch(function, block_index, inst_id, reg_id)
        })
    })
}

struct SameSlotElisionContext<'a> {
    function: &'a SelectedFunction,
    victim: VirtualRegisterId,
    definitions: &'a [StorageDefinition],
    anchored: &'a SparseBlockTable<(usize, usize)>,
    shared_reload: &'a [bool],
    span_closes: &'a super::derivation::SparseBlockLists<usize>,
    window_uses: &'a [WindowUse],
    dominance: &'a super::BlockDominance,
    victim_dead_after_spill: bool,
    mem_bits: &'a [u64],
    call_bits: &'a [u64],
    origin_index_cache: Option<selected_instructions::compaction::OriginInstructionIndex>,
    settlement_blocks_cache: Option<Vec<bool>>,
}

fn plan_same_slot_elisions(
    context: SameSlotElisionContext<'_>,
    classified: &mut RawCandidateSlots,
    assignment: &mut Assignment,
) -> (
    Option<selected_instructions::compaction::OriginInstructionIndex>,
    Option<Vec<bool>>,
) {
    let SameSlotElisionContext {
        function,
        victim,
        definitions,
        anchored,
        shared_reload,
        span_closes,
        window_uses,
        dominance,
        victim_dead_after_spill,
        mem_bits,
        call_bits,
        mut origin_index_cache,
        mut settlement_blocks_cache,
    } = context;
    let settlement_blocks = if function.boundary_settlements.is_empty() {
        None
    } else {
        Some(settlement_blocks_cache.get_or_insert_with(|| {
            let mut flags = vec![false; function.blocks.len()];
            for settlement in &function.boundary_settlements {
                if let Some(block_index) = function.block_index(settlement.block) {
                    flags[block_index] = true;
                }
            }
            flags
        }))
    };
    let block_has_settlements = |block_index: usize| {
        settlement_blocks
            .as_ref()
            .is_some_and(|flags| flags[block_index])
    };
    let mut elided_instruction_slots: Option<Vec<u32>> = None;
    let mut binding_rewrite_slots: Option<Vec<u32>> = None;
    let origin_index = &mut origin_index_cache;
    let victim_rebound_at_block_start = function.virtual_register(victim).is_some_and(|reg| {
        matches!(
            reg.origin,
            selected_instructions::VirtualRegisterOrigin::AbiTransport { .. }
        )
    }) && definitions
        .iter()
        .any(|def| def.register == victim && matches!(def.position, StoragePosition::BlockStart));

    // Direction A: `victim -> Copy* -> Store64(target)` where `victim` reloads from `target`.
    for usage in window_uses {
        let block_index = usage.block;
        let use_pos = usage.index;
        if block_has_settlements(block_index) {
            continue;
        }
        if shared_reload[block_index] && usage.reload == use_pos {
            let closes = span_closes.block_slice(block_index);
            let next_close = closes[closes.partition_point(|&c| c < use_pos)..]
                .first()
                .copied();
            let load_insts = &assignment.loads[block_index].instructions;
            let next_use = load_insts
                .get(load_insts.partition_point(|&(idx, _)| idx <= use_pos))
                .map(|&(idx, _)| idx);
            let starves_later_shared_use = if let Some(later) = next_use {
                next_close.is_none_or(|c| c >= later)
            } else {
                assignment.loads[block_index].end_of_block.is_some() && next_close.is_none()
            };
            if starves_later_shared_use {
                continue;
            }
        }
        // A shared register can outlive its slot's contents. Removing
        // the store is valid only if the slot still holds the value read
        // by the actual reload, including writes before this use.
        let load_slot = assignment.load_slot(block_index, usage.reload);
        if load_slot == assignment.private {
            continue;
        }
        let Some(slot_idx) = classified.slot_index(load_slot) else {
            continue;
        };
        let Some(accesses) = classified.get(slot_idx) else {
            continue;
        };
        let Some(chain) = find_forward_spill_store_chain(
            function,
            block_index,
            use_pos,
            victim,
            mem_bits,
            call_bits,
        ) else {
            continue;
        };
        if chain.target_slot != load_slot {
            continue;
        }
        let touches_anchor = anchored.block_slice(block_index).iter().any(|&(a_idx, _)| {
            function.blocks[block_index]
                .instructions
                .get(a_idx)
                .is_some_and(|inst| chain.chain_ids.contains(&inst.id))
        });
        if touches_anchor {
            continue;
        }
        let intervening_existing_store =
            accesses
                .block_accesses(block_index)
                .iter()
                .any(|&(idx, ev)| {
                    matches!(ev, Event::ExistingStore)
                        && idx >= usage.reload
                        && idx < chain.store_pos
                });
        let intervening_new_store =
            anchored
                .block_slice(block_index)
                .iter()
                .any(|&(idx, def_idx)| {
                    idx >= usage.reload
                        && idx < chain.store_pos
                        && assignment.stores[def_idx] == load_slot
                });
        if intervening_existing_store || intervening_new_store {
            continue;
        }
        let origins = origin_index.get_or_insert_with(|| {
            selected_instructions::compaction::OriginInstructionIndex::from_function(function)
        });
        if chain_has_protected_origin(
            function,
            block_index,
            origins,
            &chain.chain_ids,
            &chain.dead_regs,
            victim,
            victim_rebound_at_block_start,
        ) {
            continue;
        }
        for id in chain.chain_ids {
            push_unique_indexed(
                &mut assignment.elided_instructions,
                &mut elided_instruction_slots,
                (block_index, id),
            );
        }
        if let Some((old_arg, param)) = chain.binding_rewrite {
            push_unique_indexed(
                &mut assignment.binding_rewrites,
                &mut binding_rewrite_slots,
                (block_index, old_arg, victim, param),
            );
        }
    }

    // Direction B: `Load64Frame(src) -> Copy* -> def` where `def` stores into `src`.
    let mut protected_replacement_regs: Vec<VirtualRegisterId> = Vec::new();
    for (def_idx, definition) in definitions.iter().enumerate() {
        let StoragePosition::AfterInstruction(def_id) = definition.position else {
            continue;
        };
        let block_index = definition.block_index;
        if block_has_settlements(block_index) {
            continue;
        }
        let store_slot = assignment.stores[def_idx];
        if store_slot == assignment.private {
            continue;
        }
        let Some(slot_idx) = classified.slot_index(store_slot) else {
            continue;
        };
        let Some(accesses) = classified.get(slot_idx) else {
            continue;
        };
        let Some(chain) = find_backward_spill_load_chain(&BackwardLoadChainInputs {
            function,
            block_index,
            def_id,
            def_reg: definition.register,
            victim,
            definitions,
            def_idx,
            dominance,
            victim_dead_after_spill,
            already_elided: &assignment.elided_instructions,
            protected_registers: &protected_replacement_regs,
            mem_bits,
            call_bits,
        }) else {
            continue;
        };
        if chain.source_slot != store_slot {
            continue;
        }
        let intervening_existing_store =
            accesses
                .block_accesses(block_index)
                .iter()
                .any(|&(idx, ev)| {
                    matches!(ev, Event::ExistingStore)
                        && idx > chain.load_pos
                        && idx <= chain.def_pos
                });
        let intervening_new_store =
            anchored
                .block_slice(block_index)
                .iter()
                .any(|&(idx, other_def)| {
                    other_def != def_idx
                        && idx >= chain.load_pos
                        && idx <= chain.def_pos
                        && assignment.stores[other_def] == store_slot
                });
        if intervening_existing_store || intervening_new_store {
            continue;
        }
        assignment.elided_stores.push(def_idx);
        let dead_touches_victim = chain.dead_ids.iter().any(|&id| {
            function
                .blocks
                .instruction_index_in_block(block_index, id)
                .is_some_and(|instruction_index| {
                    function.blocks[block_index].instructions[instruction_index]
                        .operands
                        .iter()
                        .any(|op| op.virtual_register == victim)
                })
        });
        let dead_touches_protected_origin = !chain.dead_ids.is_empty() && {
            let origins = origin_index.get_or_insert_with(|| {
                selected_instructions::compaction::OriginInstructionIndex::from_function(function)
            });
            chain_has_protected_origin(
                function,
                block_index,
                origins,
                &chain.dead_ids,
                &chain.dead_regs,
                victim,
                victim_rebound_at_block_start,
            )
        };
        let dead_touches_other_anchor =
            anchored
                .block_slice(block_index)
                .iter()
                .any(|&(a_idx, other_def)| {
                    other_def != def_idx
                        && function.blocks[block_index]
                            .instructions
                            .get(a_idx)
                            .is_some_and(|inst| chain.dead_ids.contains(&inst.id))
                });
        if !dead_touches_victim && !dead_touches_other_anchor && !dead_touches_protected_origin {
            for id in chain.dead_ids {
                push_unique_indexed(
                    &mut assignment.elided_instructions,
                    &mut elided_instruction_slots,
                    (block_index, id),
                );
            }
            if let Some((old_arg, new_arg, param)) = chain.binding_rewrite {
                push_unique_indexed(
                    &mut assignment.binding_rewrites,
                    &mut binding_rewrite_slots,
                    (block_index, old_arg, new_arg, param),
                );
                if !protected_replacement_regs.contains(&new_arg) {
                    protected_replacement_regs.push(new_arg);
                }
            }
        }
    }
    (origin_index_cache, settlement_blocks_cache)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn small_u32_set_tracks_entries_across_inline_spill_and_growth() {
        let mut set = SmallU32Set::new();
        assert!(!set.insert(u32::MAX));
        assert!(!set.contains(u32::MAX));
        for register_index in (0u32..80).rev() {
            assert!(!set.contains(register_index));
            assert!(set.insert(register_index));
            assert!(set.contains(register_index));
            assert!(!set.insert(register_index));
        }
        for register_index in 0u32..80 {
            assert!(set.contains(register_index));
        }
        assert!(!set.contains(999));
    }

    #[test]
    fn push_unique_indexed_preserves_order_across_spill_and_growth() {
        let mut items = Vec::new();
        let mut index_slots = None;
        for entry_index in 0usize..64 {
            push_unique_indexed(&mut items, &mut index_slots, (entry_index % 4, entry_index));
            push_unique_indexed(&mut items, &mut index_slots, (entry_index % 4, entry_index));
        }
        assert_eq!(items.len(), 64);
        assert!(index_slots.is_some());
        for (entry_index, &item) in items.iter().enumerate() {
            assert_eq!(item, (entry_index % 4, entry_index));
        }
    }

    #[test]
    fn same_slot_binding_replacement_requires_dominance_dead_victim_and_surviving_definition() {
        use selected_instructions::{
            FrameStorageSlotId, SelectedBlock, SelectedBlockId, SelectedBlockOrigin,
            SelectedBlocks, SelectedFunctionContracts, SelectedInstructionProvenance,
            SelectedLocalStorageSlot, SelectedOperand, SelectedSuccessor, SelectedSuccessorRole,
            SelectedTerminator, SelectedValueBinding, SelectedValueTransport,
            VirtualRegisterOrigin,
        };
        use semantic_vocabulary::{BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ValueId};
        use std::sync::Arc;
        use target_vocabulary::ValueBinding;

        let machine = MachineId::new(1).unwrap();
        let i64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());
        let gpr = RegisterClassId(0);
        let shared_slot = LocalStorageSlotId::Spill {
            register: VirtualRegisterId(99),
        };
        let semantic_arg = ValueId::new(7).unwrap();
        let victim = VirtualRegisterId(3);
        let mk_inst = |id: u32, kind: SelectedInstructionKind, operands: Vec<SelectedOperand>| {
            SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint: register_model::RegisterConstraintKey::instruction(1),
                operands: operands.into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            }
        };
        let op = |operand: u16, reg: u32, access: RegisterOperandAccess| SelectedOperand {
            operand,
            virtual_register: VirtualRegisterId(reg),
            class: gpr,
            access,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let mk_vreg = |id: u32, origin: VirtualRegisterOrigin| VirtualRegister {
            id: VirtualRegisterId(id),
            class: gpr,
            scalar_type: i64_ty,
            origin,
            entry_fixed_view: None,
            definition_site: None,
        };
        let mk_succ =
            |block: u32, edge: u32, bindings: Vec<SelectedValueBinding>| SelectedSuccessor {
                role: SelectedSuccessorRole::Semantic,
                block: SelectedBlockId(block),
                source_target: BlockId::new(u64::from(block + 1)).unwrap(),
                psi_edge: Some(EdgeId::new(u64::from(edge)).unwrap()),
                bindings,
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            };

        // Diamond CFG: B0 -> (B1, B2) -> B3.
        // r0 (inst 0 in B0) dominates B1 and B2.
        // r1 (inst 1 in B1) is a Load64Frame(shared_slot) feeding B3's victim param.
        // r2 (inst 2 in B2) is a sibling Load64Frame(shared_slot) with the SAME semantic_arg,
        // placed FIRST in `virtual_registers` so naive scanning would pick non-dominating r2!
        let function = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                machine,
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: vec![SelectedLocalStorageSlot {
                    id: shared_slot,
                    byte_size: 8,
                    alignment: 8,
                    reason: selected_instructions::StackSlotReason::for_test_slot(shared_slot),
                }],
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vec![
                    mk_vreg(
                        2,
                        VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(2),
                            source_value: semantic_arg,
                        },
                    ),
                    mk_vreg(
                        1,
                        VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(1),
                            source_value: semantic_arg,
                        },
                    ),
                    mk_vreg(
                        0,
                        VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(0),
                            source_value: semantic_arg,
                        },
                    ),
                    mk_vreg(
                        3,
                        VirtualRegisterOrigin::BlockParameter {
                            block: SelectedBlockId(3),
                            parameter_index: 0,
                            source_value: ValueId::new(8).unwrap(),
                        },
                    ),
                ],
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![mk_inst(
                        0,
                        SelectedInstructionKind::CopyI64,
                        vec![
                            op(0, 99, RegisterOperandAccess::Use),
                            op(1, 0, RegisterOperandAccess::Def),
                        ],
                    )],
                    terminator: SelectedTerminator::ConditionalBranch {
                        instruction: mk_inst(
                            10,
                            SelectedInstructionKind::BranchIfNonZeroI64,
                            vec![op(0, 0, RegisterOperandAccess::Use)],
                        ),
                        when_nonzero: mk_succ(1, 1, Vec::new()),
                        when_zero: mk_succ(2, 2, Vec::new()),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: vec![mk_inst(
                        1,
                        SelectedInstructionKind::Load64Frame {
                            slot: FrameStorageSlotId::Local(shared_slot),
                            byte_offset: 0,
                        },
                        vec![op(0, 1, RegisterOperandAccess::Def)],
                    )],
                    terminator: SelectedTerminator::Jump {
                        instruction: mk_inst(11, SelectedInstructionKind::Jump, Vec::new()),
                        successor: mk_succ(
                            3,
                            3,
                            vec![SelectedValueBinding {
                                semantic: ValueBinding {
                                    argument: semantic_arg,
                                    parameter: ValueId::new(8).unwrap(),
                                    scalar_type: i64_ty,
                                },
                                transport: SelectedValueTransport::Registers {
                                    argument: VirtualRegisterId(1),
                                    parameter: victim,
                                },
                            }],
                        ),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                    instructions: vec![mk_inst(
                        2,
                        SelectedInstructionKind::Load64Frame {
                            slot: FrameStorageSlotId::Local(shared_slot),
                            byte_offset: 0,
                        },
                        vec![op(0, 2, RegisterOperandAccess::Def)],
                    )],
                    terminator: SelectedTerminator::Jump {
                        instruction: mk_inst(12, SelectedInstructionKind::Jump, Vec::new()),
                        successor: mk_succ(
                            3,
                            4,
                            vec![SelectedValueBinding {
                                semantic: ValueBinding {
                                    argument: semantic_arg,
                                    parameter: ValueId::new(8).unwrap(),
                                    scalar_type: i64_ty,
                                },
                                transport: SelectedValueTransport::Registers {
                                    argument: VirtualRegisterId(2),
                                    parameter: victim,
                                },
                            }],
                        ),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(3),
                    origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Return {
                        instruction: mk_inst(13, SelectedInstructionKind::ReturnUnit, Vec::new()),
                        psi_return_edge: EdgeId::new(5).unwrap(),
                    },
                },
            ]),
        };

        let dominance = super::super::BlockDominance::of_function(0, &function).unwrap();
        let definitions = vec![StorageDefinition {
            block_index: 1,
            position: StoragePosition::AfterInstruction(SelectedInstructionId(1)),
            register: VirtualRegisterId(1),
        }];

        // 1. Replacement skips non-dominating sibling r2 and picks dominating r0.
        let replacement = find_surviving_binding_replacement(&SurvivingBindingReplacementQuery {
            function: &function,
            dominance: &dominance,
            target_block_index: 1,
            semantic_argument: semantic_arg,
            scalar_type: i64_ty,
            class: gpr,
            excluded_regs: &[VirtualRegisterId(1)],
            excluded_insts: &[SelectedInstructionId(1)],
            already_elided: &[],
        });
        assert_eq!(replacement, Some(VirtualRegisterId(0)));

        // 2. If r0's defining instruction was already elided, no replacement is returned.
        let none_when_elided =
            find_surviving_binding_replacement(&SurvivingBindingReplacementQuery {
                function: &function,
                dominance: &dominance,
                target_block_index: 1,
                semantic_argument: semantic_arg,
                scalar_type: i64_ty,
                class: gpr,
                excluded_regs: &[VirtualRegisterId(1)],
                excluded_insts: &[SelectedInstructionId(1)],
                already_elided: &[(0, SelectedInstructionId(0))],
            });
        assert_eq!(none_when_elided, None);

        // 3. When victim is NOT dead after spilling (retained uses exist), Direction B
        // must not rewrite the edge binding or elide inst 1.
        let (mem_bits, call_bits) = build_inst_mem_and_call_bits(&function);
        let live_victim_chain = find_backward_spill_load_chain(&BackwardLoadChainInputs {
            function: &function,
            block_index: 1,
            def_id: SelectedInstructionId(1),
            def_reg: VirtualRegisterId(1),
            victim,
            definitions: &definitions,
            def_idx: 0,
            dominance: &dominance,
            victim_dead_after_spill: false,
            already_elided: &[],
            protected_registers: &[],
            mem_bits: &mem_bits,
            call_bits: &call_bits,
        })
        .expect("chain found");
        assert!(live_victim_chain.dead_ids.is_empty());
        assert_eq!(live_victim_chain.binding_rewrite, None);

        // 4. When victim IS dead after spilling, inst 1 is elided and rewritten to dominating r0,
        // unless r1 is protected by an earlier accepted binding rewrite.
        let dead_victim_chain = find_backward_spill_load_chain(&BackwardLoadChainInputs {
            function: &function,
            block_index: 1,
            def_id: SelectedInstructionId(1),
            def_reg: VirtualRegisterId(1),
            victim,
            definitions: &definitions,
            def_idx: 0,
            dominance: &dominance,
            victim_dead_after_spill: true,
            already_elided: &[],
            protected_registers: &[],
            mem_bits: &mem_bits,
            call_bits: &call_bits,
        })
        .expect("chain found");
        assert_eq!(dead_victim_chain.dead_ids, vec![SelectedInstructionId(1)]);
        assert_eq!(
            dead_victim_chain.binding_rewrite,
            Some((VirtualRegisterId(1), VirtualRegisterId(0), victim))
        );

        let protected_chain = find_backward_spill_load_chain(&BackwardLoadChainInputs {
            function: &function,
            block_index: 1,
            def_id: SelectedInstructionId(1),
            def_reg: VirtualRegisterId(1),
            victim,
            definitions: &definitions,
            def_idx: 0,
            dominance: &dominance,
            victim_dead_after_spill: true,
            already_elided: &[],
            protected_registers: &[VirtualRegisterId(1)],
            mem_bits: &mem_bits,
            call_bits: &call_bits,
        })
        .expect("chain found");
        assert!(protected_chain.dead_ids.is_empty());
        assert_eq!(protected_chain.binding_rewrite, None);
    }

    #[test]
    fn compiler_spill_and_pure_copy_recognizers_reject_inlined_obligations() {
        let slot = LocalStorageSlotId::Spill {
            register: VirtualRegisterId(0),
        };
        let mut store = SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::Store64 {
                slot: selected_instructions::FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            constraint: register_model::RegisterConstraintKey::instruction(0),
            operands: (vec![selected_instructions::SelectedOperand {
                operand: 0,
                virtual_register: VirtualRegisterId(0),
                access: RegisterOperandAccess::Use,
                class: register_model::RegisterClassId(0),
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }])
            .into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: selected_instructions::SelectedInstructionProvenance::default(),
        };
        assert_eq!(
            is_compiler_spill_store64(&store),
            Some((VirtualRegisterId(0), slot))
        );
        store.provenance.push_inlined_obligation(
            semantic_vocabulary::MachineId::new(5).unwrap(),
            semantic_vocabulary::ObligationId::new(7).unwrap(),
        );
        assert_eq!(is_compiler_spill_store64(&store), None);

        let mut load = SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::Load64Frame {
                slot: selected_instructions::FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            constraint: register_model::RegisterConstraintKey::instruction(0),
            operands: (vec![selected_instructions::SelectedOperand {
                operand: 0,
                virtual_register: VirtualRegisterId(1),
                access: RegisterOperandAccess::Def,
                class: register_model::RegisterClassId(0),
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }])
            .into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: selected_instructions::SelectedInstructionProvenance::default(),
        };
        assert_eq!(
            is_compiler_spill_load64(&load),
            Some((VirtualRegisterId(1), slot))
        );
        load.provenance.push_inlined_obligation(
            semantic_vocabulary::MachineId::new(5).unwrap(),
            semantic_vocabulary::ObligationId::new(8).unwrap(),
        );
        assert_eq!(is_compiler_spill_load64(&load), None);
    }

    #[test]
    fn binding_replacement_uses_actual_entry_block_and_rejects_same_block_terminator_def() {
        use selected_instructions::{
            SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedFunction,
            SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId,
            SelectedInstructionKind, SelectedSuccessor, SelectedSuccessorRole, SelectedTerminator,
            VirtualRegister, VirtualRegisterOrigin,
        };
        use semantic_vocabulary::{
            BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ScalarType, ValueId,
        };

        let i64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());
        let gpr = register_model::RegisterClassId(0);
        let semantic_arg = ValueId::new(99).unwrap();
        let mk_inst = |id: u32, kind: SelectedInstructionKind| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: register_model::RegisterConstraintKey::instruction(0),
            operands: Default::default(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: Default::default(),
        };
        let mk_succ = |edge: u64, block: u32| SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: Some(EdgeId::new(edge).unwrap()),
            block: SelectedBlockId(block),
            source_target: BlockId::new(u64::from(block) + 1).unwrap(),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        };

        // Block 0 is unreachable; block 1 is `entry_block` -> block 2 (target).
        let entry_param = VirtualRegister {
            id: VirtualRegisterId(0),
            scalar_type: i64_ty,
            class: gpr,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: semantic_arg,
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        };
        let same_block_term_result = VirtualRegister {
            id: VirtualRegisterId(1),
            scalar_type: i64_ty,
            class: gpr,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(20),
                source_value: semantic_arg,
            },
            definition_site: None,
            entry_fixed_view: None,
        };
        let function = SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vec![entry_param, same_block_term_result],
            }),
            entry_block: SelectedBlockId(1),
            blocks: selected_instructions::SelectedBlocks::from(vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Return {
                        instruction: mk_inst(10, SelectedInstructionKind::ReturnUnit),
                        psi_return_edge: EdgeId::new(1).unwrap(),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Jump {
                        instruction: mk_inst(11, SelectedInstructionKind::Jump),
                        successor: mk_succ(2, 2),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Return {
                        instruction: mk_inst(20, SelectedInstructionKind::ReturnUnit),
                        psi_return_edge: EdgeId::new(3).unwrap(),
                    },
                },
            ]),
        };

        let dominance = super::super::BlockDominance::of_function(0, &function).unwrap();
        // EntryParameter is valid at block 2 because entry_block (1) dominates block 2,
        // even though block 0 is unreachable and does NOT dominate block 2.
        let found_entry = find_surviving_binding_replacement(&SurvivingBindingReplacementQuery {
            function: &function,
            dominance: &dominance,
            target_block_index: 2,
            semantic_argument: semantic_arg,
            scalar_type: i64_ty,
            class: gpr,
            excluded_regs: &[VirtualRegisterId(1)],
            excluded_insts: &[],
            already_elided: &[],
        });
        assert_eq!(found_entry, Some(VirtualRegisterId(0)));

        // Same-block terminator result (inst 20) must be rejected as a replacement in block 2.
        let rejected_term = find_surviving_binding_replacement(&SurvivingBindingReplacementQuery {
            function: &function,
            dominance: &dominance,
            target_block_index: 2,
            semantic_argument: semantic_arg,
            scalar_type: i64_ty,
            class: gpr,
            excluded_regs: &[VirtualRegisterId(0)],
            excluded_insts: &[],
            already_elided: &[],
        });
        assert_eq!(rejected_term, None);
    }
}
