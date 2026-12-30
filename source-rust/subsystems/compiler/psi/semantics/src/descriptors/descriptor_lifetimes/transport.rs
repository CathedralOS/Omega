// Support for descriptor_lifetimes: runs forward may-transport and must-refinement dataflow over compact descriptor location bitsets.

use super::lifetimes::{FlowPredecessors, root_bit};
use super::live_positions::{DeadTailCutoff, DescriptorStart, LocationsByPosition};
use super::{DescriptorLocation, DescriptorPosition, DescriptorSteps};
use crate::descriptor_results::{FlatIdMap, FlatIdSet};
use arena::BuildIndexHasher;
use std::cell::RefCell;
use std::hash::BuildHasher;

pub(super) fn transported_locations(
    steps: &impl DescriptorSteps,
    birth: DescriptorPosition,
    descriptor: &DescriptorLocation,
    start: DescriptorStart,
    invalidate_containers: bool,
    surviving: Option<&mut LocationsByPosition>,
) -> LocationsByPosition {
    transported_locations_with_predecessors(
        steps,
        None,
        None,
        None,
        birth,
        descriptor,
        start,
        invalidate_containers,
        true,
        surviving,
    )
}

#[derive(Clone)]
pub(crate) enum LocSet {
    Small(u64), // Inline bitset for location IDs 0..64; avoids heap allocation in the common case.
    Large(Vec<u64>), // Multi-word fallback once any location ID reaches 64.
}

impl Default for LocSet {
    #[inline]
    fn default() -> Self {
        Self::Small(0)
    }
}

impl PartialEq for LocSet {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Small(left_bits), Self::Small(right_bits)) => left_bits == right_bits,
            (Self::Small(small_bits), Self::Large(large_words))
            | (Self::Large(large_words), Self::Small(small_bits)) => {
                large_words.first().copied().unwrap_or(0) == *small_bits
                    && large_words.iter().skip(1).all(|&word| word == 0)
            }
            (Self::Large(left_words), Self::Large(right_words)) => {
                let word_count = left_words.len().max(right_words.len());
                (0..word_count).all(|word_index| {
                    left_words.get(word_index).copied().unwrap_or(0)
                        == right_words.get(word_index).copied().unwrap_or(0)
                })
            }
        }
    }
}

impl Eq for LocSet {}

impl LocSet {
    const EMPTY: Self = Self::Small(0);

    #[inline]
    pub(crate) fn is_empty(&self) -> bool {
        match self {
            Self::Small(bits) => *bits == 0,
            Self::Large(words) => words.iter().all(|&word| word == 0),
        }
    }

    #[inline]
    pub(crate) fn contains(&self, location_id: u32) -> bool {
        let word_index = (location_id / 64) as usize;
        let location_bit = 1u64 << (location_id % 64);
        match self {
            Self::Small(bits) => word_index == 0 && (*bits & location_bit) != 0,
            Self::Large(words) => words
                .get(word_index)
                .is_some_and(|&word| (word & location_bit) != 0),
        }
    }

    #[inline]
    fn insert(&mut self, location_id: u32) -> bool {
        let word_index = (location_id / 64) as usize;
        let location_bit = 1u64 << (location_id % 64);
        match self {
            Self::Small(bits) if word_index == 0 => {
                let previous_bits = *bits;
                *bits |= location_bit;
                *bits != previous_bits
            }
            Self::Small(bits) => {
                let mut words = vec![0u64; word_index + 1];
                words[0] = *bits;
                words[word_index] = location_bit;
                *self = Self::Large(words);
                true
            }
            Self::Large(words) => {
                if word_index >= words.len() {
                    words.resize(word_index + 1, 0);
                }
                let previous_bits = words[word_index];
                words[word_index] |= location_bit;
                words[word_index] != previous_bits
            }
        }
    }

    #[inline]
    fn union_with(&mut self, other: &Self) -> bool {
        match (self, other) {
            (Self::Small(destination_bits), Self::Small(source_bits)) => {
                let previous_bits = *destination_bits;
                *destination_bits |= *source_bits;
                *destination_bits != previous_bits
            }
            (Self::Large(destination_words), Self::Small(source_bits)) => {
                if *source_bits == 0 {
                    return false;
                }
                if destination_words.is_empty() {
                    destination_words.push(*source_bits);
                    return true;
                }
                let previous_bits = destination_words[0];
                destination_words[0] |= *source_bits;
                destination_words[0] != previous_bits
            }
            (this @ Self::Small(_), Self::Large(source_words)) => {
                let Self::Small(previous_first) = *this else {
                    unreachable!();
                };
                if source_words.iter().skip(1).all(|&word| word == 0) {
                    let source_first = source_words.first().copied().unwrap_or(0);
                    *this = Self::Small(previous_first | source_first);
                    return (previous_first | source_first) != previous_first;
                }
                let mut words = source_words.clone();
                words[0] |= previous_first;
                let changed =
                    words[0] != previous_first || words.iter().skip(1).any(|&word| word != 0);
                *this = Self::Large(words);
                changed
            }
            (Self::Large(destination_words), Self::Large(source_words)) => {
                if source_words.len() > destination_words.len() {
                    destination_words.resize(source_words.len(), 0);
                }
                let mut changed = false;
                for (destination_word, &source_word) in
                    destination_words.iter_mut().zip(source_words.iter())
                {
                    let previous_word = *destination_word;
                    *destination_word |= source_word;
                    if *destination_word != previous_word {
                        changed = true;
                    }
                }
                changed
            }
        }
    }

    #[inline]
    fn intersect_with(&mut self, other: &Self) {
        match (self, other) {
            (Self::Small(destination_bits), Self::Small(source_bits)) => {
                *destination_bits &= *source_bits
            }
            (Self::Small(destination_bits), Self::Large(source_words)) => {
                *destination_bits &= source_words.first().copied().unwrap_or(0)
            }
            (Self::Large(destination_words), Self::Small(source_bits)) => {
                if let Some(first) = destination_words.first_mut() {
                    *first &= *source_bits;
                }
                for word in destination_words.iter_mut().skip(1) {
                    *word = 0;
                }
            }
            (Self::Large(destination_words), Self::Large(source_words)) => {
                for (word_index, destination_word) in destination_words.iter_mut().enumerate() {
                    *destination_word &= source_words.get(word_index).copied().unwrap_or(0);
                }
            }
        }
    }

    #[inline]
    pub(crate) fn for_each_bit(&self, mut visit: impl FnMut(u32)) {
        match self {
            Self::Small(bits) => {
                let mut bits = *bits;
                while bits != 0 {
                    let trailing_zero_count = bits.trailing_zeros();
                    visit(trailing_zero_count);
                    bits &= bits - 1;
                }
            }
            Self::Large(words) => {
                for (word_index, &word) in words.iter().enumerate() {
                    let mut bits = word;
                    let base = (word_index as u32) * 64;
                    while bits != 0 {
                        let trailing_zero_count = bits.trailing_zeros();
                        visit(base + trailing_zero_count);
                        bits &= bits - 1;
                    }
                }
            }
        }
    }

    #[inline]
    fn filter_bits(&self, mut keep: impl FnMut(u32) -> bool) -> Self {
        match self {
            Self::Small(bits) => {
                let mut remaining = *bits;
                let mut out = 0u64;
                while remaining != 0 {
                    let trailing_zero_count = remaining.trailing_zeros();
                    if keep(trailing_zero_count) {
                        out |= 1u64 << trailing_zero_count;
                    }
                    remaining &= remaining - 1;
                }
                Self::Small(out)
            }
            Self::Large(words) => {
                let mut out = vec![0u64; words.len()];
                for (word_index, &word) in words.iter().enumerate() {
                    let mut remaining = word;
                    let base = (word_index as u32) * 64;
                    let mut filtered_word = 0u64;
                    while remaining != 0 {
                        let trailing_zero_count = remaining.trailing_zeros();
                        if keep(base + trailing_zero_count) {
                            filtered_word |= 1u64 << trailing_zero_count;
                        }
                        remaining &= remaining - 1;
                    }
                    out[word_index] = filtered_word;
                }
                Self::Large(out)
            }
        }
    }

    fn to_flat_set(&self, locs: &[DescriptorLocation]) -> FlatIdSet<DescriptorLocation> {
        let mut set = FlatIdSet::new();
        self.for_each_bit(|id| {
            set.insert(locs[id as usize].clone());
        });
        set
    }
}

/// Compact per-position descriptor location sets using dense bitsets over
/// a shared location table, avoiding per-position `BTreeSet` allocations.
pub(crate) struct CompactLocations {
    pub(crate) locs: Vec<DescriptorLocation>,
    /// Entries `(pos_idx, loc_set)` sorted by `pos_idx`, with non-empty sets.
    pub(crate) by_pos: Vec<(u32, LocSet)>,
    /// Rare entries for positions outside `FlowPredecessors::positions`.
    pub(crate) overflow: Vec<(DescriptorPosition, LocSet)>,
}

impl CompactLocations {
    pub(crate) fn empty() -> Self {
        Self {
            locs: Vec::new(),
            by_pos: Vec::new(),
            overflow: Vec::new(),
        }
    }

    #[inline]
    pub(crate) fn is_empty(&self) -> bool {
        self.by_pos.is_empty() && self.overflow.is_empty()
    }

    #[inline]
    pub(crate) fn loc_id(&self, loc: &DescriptorLocation) -> Option<u32> {
        self.locs
            .iter()
            .position(|existing| existing == loc)
            .map(|location_index| location_index as u32)
    }

    #[inline]
    pub(crate) fn set_at_pos(&self, position_index: u32) -> Option<&LocSet> {
        self.by_pos
            .binary_search_by_key(&position_index, |&(entry_position_index, _)| {
                entry_position_index
            })
            .ok()
            .map(|entry_index| &self.by_pos[entry_index].1)
    }

    #[inline]
    pub(crate) fn set_at_overflow(&self, position: DescriptorPosition) -> Option<&LocSet> {
        self.overflow
            .binary_search_by_key(&position, |&(entry_position, _)| entry_position)
            .ok()
            .map(|entry_index| &self.overflow[entry_index].1)
    }

    #[cfg(test)]
    pub(crate) fn to_btree_map(&self, positions: &[DescriptorPosition]) -> LocationsByPosition {
        let mut out = FlatIdMap::new();
        for &(pos_idx, ref set) in &self.by_pos {
            if !set.is_empty() {
                out.insert(positions[pos_idx as usize], set.to_flat_set(&self.locs));
            }
        }
        for &(pos, ref set) in &self.overflow {
            if !set.is_empty() {
                out.insert(pos, set.to_flat_set(&self.locs));
            }
        }
        out
    }
}

const SMALL_LOC_LINEAR_LIMIT: usize = 8;
const LOCATION_TABLE_INITIAL_CAPACITY: usize = 32;
const EMPTY_LOCATION_BUCKET: u32 = u32::MAX;

#[inline]
fn hash_transport_loc(location: &DescriptorLocation) -> u64 {
    BuildIndexHasher.hash_one(location)
}

#[inline]
fn transport_bucket_slot(hash: u64, mask: usize) -> usize {
    let mixed = hash.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    ((mixed ^ (mixed >> 32)) as usize) & mask
}

type OverflowLocations = Vec<(DescriptorPosition, LocSet)>;

#[inline]
fn overflow_entry_mut(
    overflow: &mut OverflowLocations,
    position: DescriptorPosition,
) -> &mut LocSet {
    match overflow.binary_search_by_key(&position, |&(entry_position, _)| entry_position) {
        Ok(entry_index) => &mut overflow[entry_index].1,
        Err(entry_index) => {
            overflow.insert(entry_index, (position, LocSet::EMPTY));
            &mut overflow[entry_index].1
        }
    }
}

struct TransportLocTable {
    locs: Vec<DescriptorLocation>, // Interned locations indexed by dense u32 ID.
    /// `(root_bit, hash, cutoff_stop)` parallel to `locs`: 64-bit Bloom bit for
    /// fast root filtering, cached location hash once the open-addressed table
    /// activates, and pre-resolved dead-tail cutoff stop for this location's root.
    loc_meta: Vec<(u64, u64, Option<DescriptorPosition>)>,
    loc_buckets: Vec<u32>, // Power-of-two bucket table storing location IDs or EMPTY_LOCATION_BUCKET.
    loc_table_active: bool, // False while locs.len() <= SMALL_LOC_LINEAR_LIMIT (linear scan).
}

impl TransportLocTable {
    fn new() -> Self {
        Self {
            locs: Vec::new(),
            loc_meta: Vec::new(),
            loc_buckets: Vec::new(),
            loc_table_active: false,
        }
    }

    fn reset(&mut self) {
        self.locs.clear();
        self.loc_meta.clear();
        if self.loc_table_active {
            self.loc_buckets.fill(EMPTY_LOCATION_BUCKET);
            self.loc_table_active = false;
        }
    }

    // Drop buffers that grew past 16k entries so one giant function does not
    // pin megabytes in thread-local scratch for the rest of the thread's life.
    fn release_oversized(&mut self) {
        self.reset();
        if self.locs.capacity() > 16_384 {
            self.locs = Vec::new();
            self.loc_meta = Vec::new();
        }
        if self.loc_buckets.capacity() > 16_384 {
            self.loc_buckets = Vec::new();
            self.loc_table_active = false;
        }
    }

    fn grow_buckets(&mut self, new_capacity: usize) {
        debug_assert!(new_capacity.is_power_of_two());
        let mut new_buckets = vec![EMPTY_LOCATION_BUCKET; new_capacity];
        let mask = new_capacity - 1;
        for (location_index, &(_, hash, _)) in self.loc_meta.iter().enumerate() {
            let mut bucket_index = transport_bucket_slot(hash, mask);
            while new_buckets[bucket_index] != EMPTY_LOCATION_BUCKET {
                bucket_index = (bucket_index + 1) & mask;
            }
            new_buckets[bucket_index] = location_index as u32;
        }
        self.loc_buckets = new_buckets;
        self.loc_table_active = true;
    }

    fn activate_table(&mut self) {
        for (existing, meta) in self.locs.iter().zip(&mut self.loc_meta) {
            meta.1 = hash_transport_loc(existing);
        }
        let needed_capacity = (self.locs.len() * 2)
            .next_power_of_two()
            .max(LOCATION_TABLE_INITIAL_CAPACITY);
        if self.loc_buckets.len() >= needed_capacity {
            self.loc_buckets.fill(EMPTY_LOCATION_BUCKET);
            let mask = self.loc_buckets.len() - 1;
            for (location_index, &(_, hash, _)) in self.loc_meta.iter().enumerate() {
                let mut bucket_index = transport_bucket_slot(hash, mask);
                while self.loc_buckets[bucket_index] != EMPTY_LOCATION_BUCKET {
                    bucket_index = (bucket_index + 1) & mask;
                }
                self.loc_buckets[bucket_index] = location_index as u32;
            }
            self.loc_table_active = true;
        } else {
            self.grow_buckets(needed_capacity);
        }
    }

    fn find_bucket(&mut self, location: &DescriptorLocation) -> Result<u32, (u64, usize)> {
        if (self.locs.len() + 1) * 2 > self.loc_buckets.len() {
            let new_capacity = (self.loc_buckets.len() * 2).max(LOCATION_TABLE_INITIAL_CAPACITY);
            self.grow_buckets(new_capacity);
        }
        let hash = hash_transport_loc(location);
        let mask = self.loc_buckets.len() - 1;
        let mut bucket_index = transport_bucket_slot(hash, mask);
        loop {
            let slot = self.loc_buckets[bucket_index];
            if slot == EMPTY_LOCATION_BUCKET {
                return Err((hash, bucket_index));
            }
            let entry_index = slot as usize;
            if self.loc_meta[entry_index].1 == hash && self.locs[entry_index] == *location {
                return Ok(slot);
            }
            bucket_index = (bucket_index + 1) & mask;
        }
    }

    #[inline]
    fn intern(&mut self, loc: DescriptorLocation, cutoff: Option<&DeadTailCutoff>) -> u32 {
        if !self.loc_table_active {
            if let Some(id) = self.locs.iter().position(|existing| existing == &loc) {
                return id as u32;
            }
            let id = self.locs.len() as u32;
            let cutoff_stop = cutoff.and_then(|dead_tail| dead_tail.stop_for(loc.root));
            self.loc_meta.push((root_bit(loc.root), 0, cutoff_stop));
            self.locs.push(loc);
            if self.locs.len() > SMALL_LOC_LINEAR_LIMIT {
                self.activate_table();
            }
            return id;
        }
        match self.find_bucket(&loc) {
            Ok(existing_id) => existing_id,
            Err((hash, bucket_index)) => {
                let id = self.locs.len() as u32;
                let cutoff_stop = cutoff.and_then(|dead_tail| dead_tail.stop_for(loc.root));
                self.loc_meta.push((root_bit(loc.root), hash, cutoff_stop));
                self.locs.push(loc);
                self.loc_buckets[bucket_index] = id;
                id
            }
        }
    }

    #[inline]
    fn stops_after(&self, location_id: u32, at: DescriptorPosition) -> bool {
        self.loc_meta[location_id as usize]
            .2
            .is_some_and(|(stop_block, stop_ordinal)| at.0 == stop_block && at.1 >= stop_ordinal)
    }

    #[inline]
    fn lookup(&self, loc: &DescriptorLocation) -> Option<u32> {
        if !self.loc_table_active {
            return self
                .locs
                .iter()
                .position(|existing| existing == loc)
                .map(|id| id as u32);
        }
        let hash = hash_transport_loc(loc);
        let mask = self.loc_buckets.len() - 1;
        let mut bucket_index = transport_bucket_slot(hash, mask);
        loop {
            let slot = self.loc_buckets[bucket_index];
            if slot == EMPTY_LOCATION_BUCKET {
                return None;
            }
            let entry_index = slot as usize;
            if self.loc_meta[entry_index].1 == hash && self.locs[entry_index] == *loc {
                return Some(slot);
            }
            bucket_index = (bucket_index + 1) & mask;
        }
    }
}

#[derive(Clone)]
struct TransportPosSlot {
    established: LocSet,
    stamp: u32,
    must_seed_stamp: u32,
}

impl TransportPosSlot {
    const EMPTY: Self = Self {
        established: LocSet::EMPTY,
        stamp: 0,
        must_seed_stamp: 0,
    };
}

struct TransportScratch {
    pos_count: usize, // Position count the per-position slots are currently sized for.
    stamp: u32, // Generation counter so reset() clears established sets in O(1) without zeroing the whole Vec.
    loc_table: TransportLocTable,
    pos_slots: Vec<TransportPosSlot>, // Indexed by position: `(established, stamp)`.
    touched: Vec<u32>, // Position indices written in the current stamp so materialization skips untouched positions.
    worklist_words: Box<[u64]>, // RPO-indexed bitset worklist so joins converge in exact reverse postorder.
    worklist_min_word: usize,   // Lowest word index that may contain a pending RPO bit.
    must_seeds: Vec<u32>, // Positions with multi-predecessor joins or multi-derivation steps that need must-refinement.
    candidates: Vec<DescriptorLocation>, // Reused scratch buffer for derived locations within a single step.
}

impl TransportScratch {
    fn new() -> Self {
        Self {
            pos_count: 0,
            stamp: 0,
            loc_table: TransportLocTable::new(),
            pos_slots: Vec::new(),
            touched: Vec::new(),
            worklist_words: Box::new([]),
            worklist_min_word: 0,
            must_seeds: Vec::new(),
            candidates: Vec::new(),
        }
    }

    fn reset(&mut self, pos_count: usize) {
        self.loc_table.reset();
        self.touched.clear();
        self.must_seeds.clear();
        self.candidates.clear();
        let word_count = pos_count.div_ceil(64);
        if self.worklist_words.len() != word_count {
            self.worklist_words = vec![0u64; word_count].into_boxed_slice();
        } else if self.worklist_min_word < self.worklist_words.len() {
            self.worklist_words[self.worklist_min_word..].fill(0);
        }
        self.worklist_min_word = word_count;

        self.stamp = self.stamp.wrapping_add(1);
        if self.stamp == 0 || self.pos_count != pos_count {
            self.pos_count = pos_count;
            self.stamp = 1;
            self.pos_slots.clear();
            if self.pos_slots.capacity() > 16_384 {
                self.pos_slots = Vec::new();
            }
            self.pos_slots.resize(pos_count, TransportPosSlot::EMPTY);
        }
    }

    #[inline]
    fn enqueue_pos(&mut self, index: &FlowPredecessors<'_>, position_index: u32) {
        let rank = index.rpo_rank[position_index as usize] as usize;
        let word_index = rank >> 6;
        self.worklist_words[word_index] |= 1u64 << (rank & 63);
        if word_index < self.worklist_min_word {
            self.worklist_min_word = word_index;
        }
    }

    #[inline]
    fn pop_min_rpo(&mut self, index: &FlowPredecessors<'_>) -> Option<u32> {
        let words = &mut *self.worklist_words;
        let len = words.len();
        while self.worklist_min_word < len {
            let word = words[self.worklist_min_word];
            if word != 0 {
                let bit = word.trailing_zeros() as usize;
                words[self.worklist_min_word] = word & (word - 1);
                let rank = (self.worklist_min_word << 6) | bit;
                return Some(index.rpo_order[rank]);
            }
            self.worklist_min_word += 1;
        }
        None
    }

    // Drop buffers that grew past 16k entries so one giant function does not
    // pin megabytes in thread-local scratch for the rest of the thread's life.
    fn release_oversized(&mut self) {
        self.loc_table.release_oversized();
        self.candidates.clear();
        if self.pos_slots.capacity() > 16_384 {
            self.pos_count = 0;
            self.stamp = 0;
            self.pos_slots = Vec::new();
            self.touched = Vec::new();
            self.worklist_words = Box::new([]);
            self.worklist_min_word = 0;
            self.must_seeds = Vec::new();
        }
    }

    #[inline]
    fn push_must_seed(&mut self, position_index: u32) {
        let slot = &mut self.pos_slots[position_index as usize];
        if slot.must_seed_stamp != self.stamp {
            slot.must_seed_stamp = self.stamp;
            self.must_seeds.push(position_index);
        }
    }

    #[inline]
    fn established_is_empty(&self, position_index: u32) -> bool {
        let slot = &self.pos_slots[position_index as usize];
        slot.stamp != self.stamp || slot.established.is_empty()
    }

    #[inline]
    fn established_mut(&mut self, position_index: u32) -> &mut LocSet {
        let slot = &mut self.pos_slots[position_index as usize];
        if slot.stamp != self.stamp {
            slot.stamp = self.stamp;
            slot.established = LocSet::EMPTY;
            self.touched.push(position_index);
        }
        &mut slot.established
    }

    #[inline]
    fn set_established(&mut self, position_index: u32, value: LocSet) -> bool {
        let slot = &mut self.pos_slots[position_index as usize];
        if slot.stamp != self.stamp {
            if value.is_empty() {
                return false;
            }
            slot.stamp = self.stamp;
            slot.established = value;
            self.touched.push(position_index);
            return true;
        }
        if slot.established != value {
            slot.established = value;
            true
        } else {
            false
        }
    }
}

thread_local! {
    static TRANSPORT_SCRATCH: RefCell<TransportScratch> = RefCell::new(
        TransportScratch::new()
    );
}

pub(crate) fn purge_thread_local_scratch() {
    let _ = TRANSPORT_SCRATCH.try_with(|cell| {
        if let Ok(mut scratch) = cell.try_borrow_mut() {
            *scratch = TransportScratch::new();
        }
    });
}

fn transport_authority_mask(
    index: &FlowPredecessors<'_>,
    position_index: usize,
    before: &LocSet,
    loc_table: &mut TransportLocTable,
    candidates: &mut Vec<DescriptorLocation>,
    cutoff: Option<&DeadTailCutoff>,
    def_root_mask: u64,
    deriv_root_mask: u64,
    invalidate_containers: bool,
    may: bool,
) -> LocSet {
    let mut after = if def_root_mask == 0 {
        before.clone()
    } else {
        before.filter_bits(|id| {
            if (def_root_mask & loc_table.loc_meta[id as usize].0) == 0 {
                return true;
            }
            let location = &loc_table.locs[id as usize];
            !index.step_any_def_conflicts(position_index, location, invalidate_containers)
        })
    };
    if deriv_root_mask == 0 {
        return after;
    }
    candidates.clear();
    before.for_each_bit(|id| {
        if (deriv_root_mask & loc_table.loc_meta[id as usize].0) == 0 {
            return;
        }
        let location = &loc_table.locs[id as usize];
        index.step_for_each_auth_from(position_index, location, |source, destination| {
            if let Some(derived) = location.transported(source, destination) {
                candidates.push(derived);
            }
        });
    });
    if may {
        // Every candidate was derived directly from a `(source, destination)`
        // whose `source` is present in `before`, so the existential `may`
        // condition is already satisfied without re-scanning `derivations`.
        for candidate in candidates.drain(..) {
            let id = loc_table.intern(candidate, cutoff);
            after.insert(id);
        }
        return after;
    }
    if candidates.len() > 1 && !candidates.windows(2).all(|pair| pair[0] < pair[1]) {
        if !candidates.is_sorted() {
            candidates.sort_unstable();
        }
        candidates.dedup();
    }
    for candidate in candidates.drain(..) {
        let mut any_source = false;
        let mut ok = true;
        index.step_for_each_auth_to(position_index, &candidate, |source, destination| {
            if let Some(reverse_source) = candidate.transported(destination, source) {
                any_source = true;
                let present = loc_table
                    .lookup(&reverse_source)
                    .is_some_and(|id| before.contains(id));
                if !present {
                    ok = false;
                    return false;
                }
            }
            true
        });
        if any_source && ok {
            let id = loc_table.intern(candidate, cutoff);
            after.insert(id);
        }
    }
    after
}

fn snapshot_compact_loc_sets(
    scratch: &TransportScratch,
    overflow: &OverflowLocations,
) -> CompactLocations {
    let mut by_pos = Vec::with_capacity(scratch.touched.len());
    for &pos_idx in &scratch.touched {
        let set = &scratch.pos_slots[pos_idx as usize].established;
        if !set.is_empty() {
            by_pos.push((pos_idx, set.clone()));
        }
    }
    if by_pos.len() > 1 && !by_pos.is_sorted_by_key(|&(pos_idx, _)| pos_idx) {
        by_pos.sort_unstable_by_key(|&(pos_idx, _)| pos_idx);
    }
    let mut overflow_entries = Vec::with_capacity(overflow.len());
    for (pos, set) in overflow {
        if !set.is_empty() {
            overflow_entries.push((*pos, set.clone()));
        }
    }
    CompactLocations {
        locs: scratch.loc_table.locs.clone(),
        by_pos,
        overflow: overflow_entries,
    }
}

fn take_compact_loc_sets(
    scratch: &mut TransportScratch,
    mut overflow: OverflowLocations,
) -> CompactLocations {
    let mut by_pos = Vec::with_capacity(scratch.touched.len());
    for &pos_idx in &scratch.touched {
        let set = std::mem::replace(
            &mut scratch.pos_slots[pos_idx as usize].established,
            LocSet::EMPTY,
        );
        if !set.is_empty() {
            by_pos.push((pos_idx, set));
        }
    }
    if by_pos.len() > 1 && !by_pos.is_sorted_by_key(|&(pos_idx, _)| pos_idx) {
        by_pos.sort_unstable_by_key(|&(pos_idx, _)| pos_idx);
    }
    overflow.retain(|(_, set)| !set.is_empty());
    let locs = std::mem::take(&mut scratch.loc_table.locs);
    CompactLocations {
        locs,
        by_pos,
        overflow,
    }
}

/// Compact transport returning `(authorized, distinct_surviving)` without
/// allocating per-position `BTreeSet`s. When `include_surviving` is true and
/// `distinct_surviving` is `None`, surviving equals `authorized`.
pub(super) fn transported_locations_compact_with_predecessors(
    index: &FlowPredecessors<'_>,
    cutoff: Option<&DeadTailCutoff>,
    same_block_max: Option<DescriptorPosition>,
    birth: DescriptorPosition,
    descriptor: &DescriptorLocation,
    start: DescriptorStart,
    invalidate_containers: bool,
    include_surviving: bool,
) -> (CompactLocations, Option<CompactLocations>) {
    TRANSPORT_SCRATCH
        .try_with(|cell| match cell.try_borrow_mut() {
            Ok(mut scratch) => {
                let result = transported_locations_compact_with_scratch(
                    &mut scratch,
                    index,
                    cutoff,
                    same_block_max,
                    birth,
                    descriptor,
                    start,
                    invalidate_containers,
                    include_surviving,
                );
                scratch.release_oversized();
                Some(result)
            }
            Err(_) => None,
        })
        .ok()
        .flatten()
        .unwrap_or_else(|| {
            let mut scratch = TransportScratch::new();
            transported_locations_compact_with_scratch(
                &mut scratch,
                index,
                cutoff,
                same_block_max,
                birth,
                descriptor,
                start,
                invalidate_containers,
                include_surviving,
            )
        })
}

fn materialize_loc_sets(
    index: &FlowPredecessors<'_>,
    scratch: &TransportScratch,
    overflow: &OverflowLocations,
    steps: &impl DescriptorSteps,
    pad_empty_positions: bool,
) -> LocationsByPosition {
    let mut out = FlatIdMap::new();
    for &pos_idx in &scratch.touched {
        let set = &scratch.pos_slots[pos_idx as usize].established;
        if !set.is_empty() {
            out.insert(
                index.positions[pos_idx as usize],
                set.to_flat_set(&scratch.loc_table.locs),
            );
        }
    }
    for (pos, set) in overflow {
        if !set.is_empty() {
            out.insert(*pos, set.to_flat_set(&scratch.loc_table.locs));
        }
    }
    if pad_empty_positions {
        for (&position, _) in steps.iter() {
            out.entry_or_default(position);
        }
    }
    out
}

pub(super) fn transported_locations_with_predecessors(
    steps: &impl DescriptorSteps,
    predecessors: Option<&FlowPredecessors<'_>>,
    cutoff: Option<&DeadTailCutoff>,
    same_block_max: Option<DescriptorPosition>,
    birth: DescriptorPosition,
    descriptor: &DescriptorLocation,
    start: DescriptorStart,
    invalidate_containers: bool,
    pad_empty_positions: bool,
    surviving: Option<&mut LocationsByPosition>,
) -> LocationsByPosition {
    let owned_predecessors;
    let index = match predecessors {
        Some(predecessors) => predecessors,
        None => {
            owned_predecessors = FlowPredecessors::new(steps);
            &owned_predecessors
        }
    };
    let mut surviving = surviving;
    TRANSPORT_SCRATCH
        .try_with(|cell| match cell.try_borrow_mut() {
            Ok(mut scratch) => {
                let result = transported_locations_with_scratch(
                    &mut scratch,
                    steps,
                    index,
                    cutoff,
                    same_block_max,
                    birth,
                    descriptor,
                    start,
                    invalidate_containers,
                    pad_empty_positions,
                    surviving.as_deref_mut(),
                );
                scratch.release_oversized();
                Some(result)
            }
            Err(_) => None,
        })
        .ok()
        .flatten()
        .unwrap_or_else(|| {
            let mut scratch = TransportScratch::new();
            transported_locations_with_scratch(
                &mut scratch,
                steps,
                index,
                cutoff,
                same_block_max,
                birth,
                descriptor,
                start,
                invalidate_containers,
                pad_empty_positions,
                surviving,
            )
        })
}

fn transport_edge_loc_set(
    edge: &super::DescriptorFlowEdge,
    locs: &[DescriptorLocation],
    filtered: LocSet,
    invalidate_containers: bool,
) -> LocSet {
    filtered.filter_bits(|id| {
        let location = &locs[id as usize];
        if !edge.borrowed_header_ends.is_empty()
            && location.path.is_empty()
            && edge.borrowed_header_ends.contains(&location.root)
        {
            return false;
        }
        for definition in &edge.definitions {
            if definition.contains(location)
                || (invalidate_containers && location.contains(definition))
            {
                return false;
            }
        }
        for parameter in &edge.parameters {
            if parameter.contains(location)
                || (invalidate_containers && location.contains(parameter))
            {
                return false;
            }
        }
        true
    })
}

/// Transports `filtered` across a binding-bearing edge (`edge.effects.is_empty()`)
/// directly on `LocSet` bitsets without materializing `FlatIdSet`s.
fn transport_edge_with_bindings_loc_set(
    edge: &super::DescriptorFlowEdge,
    loc_table: &mut TransportLocTable,
    candidates: &mut Vec<DescriptorLocation>,
    cutoff: Option<&DeadTailCutoff>,
    filtered: LocSet,
    invalidate_containers: bool,
    may: bool,
) -> LocSet {
    let mut transported = transport_edge_loc_set(
        edge,
        &loc_table.locs,
        filtered.clone(),
        invalidate_containers,
    );
    let mut binding_source_mask = 0u64;
    for binding in &edge.bindings {
        binding_source_mask |= root_bit(binding.source.observation().root);
    }
    if binding_source_mask == 0 {
        return transported;
    }
    let mut any_matching_source = false;
    filtered.for_each_bit(|id| {
        if (binding_source_mask & loc_table.loc_meta[id as usize].0) != 0 {
            any_matching_source = true;
        }
    });
    if !any_matching_source {
        return transported;
    }
    candidates.clear();
    if invalidate_containers {
        filtered.for_each_bit(|id| {
            if (binding_source_mask & loc_table.loc_meta[id as usize].0) == 0 {
                return;
            }
            let location = &loc_table.locs[id as usize];
            for (source, destination) in edge.derivations() {
                if let Some(derived) = location.transported(source, destination)
                    && edge
                        .bindings
                        .iter()
                        .any(|binding| binding.parameter.contains(&derived))
                {
                    candidates.push(derived);
                }
            }
        });
    } else {
        filtered.for_each_bit(|id| {
            if (binding_source_mask & loc_table.loc_meta[id as usize].0) == 0 {
                return;
            }
            let location = &loc_table.locs[id as usize];
            for (source, destination) in edge.authority_derivations() {
                if let Some(derived) = location.transported(source, destination)
                    && edge
                        .bindings
                        .iter()
                        .any(|binding| binding.parameter.contains(&derived))
                {
                    candidates.push(derived);
                }
            }
        });
    }
    if may {
        for candidate in candidates.drain(..) {
            let id = loc_table.intern(candidate, cutoff);
            transported.insert(id);
        }
    } else if !candidates.is_empty() {
        if candidates.len() > 1 && !candidates.windows(2).all(|pair| pair[0] < pair[1]) {
            if !candidates.is_sorted() {
                candidates.sort_unstable();
            }
            candidates.dedup();
        }
        for candidate in candidates.drain(..) {
            let mut any_source = false;
            let mut all_present = true;
            if invalidate_containers {
                for (source, destination) in edge.derivations() {
                    if let Some(reverse_source) = candidate.transported(destination, source) {
                        any_source = true;
                        if !loc_table
                            .lookup(&reverse_source)
                            .is_some_and(|id| filtered.contains(id))
                        {
                            all_present = false;
                            break;
                        }
                    }
                }
            } else {
                for (source, destination) in edge.authority_derivations() {
                    if let Some(reverse_source) = candidate.transported(destination, source) {
                        any_source = true;
                        if !loc_table
                            .lookup(&reverse_source)
                            .is_some_and(|id| filtered.contains(id))
                        {
                            all_present = false;
                            break;
                        }
                    }
                }
            }
            if any_source && all_present {
                let id = loc_table.intern(candidate, cutoff);
                transported.insert(id);
            }
        }
    }
    if !invalidate_containers {
        candidates.clear();
        filtered.for_each_bit(|id| {
            if (binding_source_mask & loc_table.loc_meta[id as usize].0) == 0 {
                return;
            }
            let location = &loc_table.locs[id as usize];
            candidates.extend(edge.borrowed_authority(location));
        });
        for borrowed in candidates.drain(..) {
            let id = loc_table.intern(borrowed, cutoff);
            transported.insert(id);
        }
    }
    transported
}

/// Runs the forward `may` transport pass, populating `scratch` and returning
/// `(desc_id, birth_idx, needs_must_pass, overflow)`.
fn run_forward_may_pass(
    scratch: &mut TransportScratch,
    index: &FlowPredecessors<'_>,
    cutoff: Option<&DeadTailCutoff>,
    same_block_max: Option<DescriptorPosition>,
    birth: DescriptorPosition,
    descriptor: &DescriptorLocation,
    start: DescriptorStart,
    invalidate_containers: bool,
) -> (u32, Option<u32>, bool, OverflowLocations) {
    let pos_count = index.positions.len();
    scratch.reset(pos_count);
    let desc_id = scratch.loc_table.intern(descriptor.clone(), cutoff);

    let mut overflow = OverflowLocations::new();
    let birth_idx = index.position_index(birth);
    if start == DescriptorStart::AtEntry {
        if let Some(birth_index) = birth_idx {
            scratch.established_mut(birth_index).insert(desc_id);
        } else {
            overflow_entry_mut(&mut overflow, birth).insert(desc_id);
        }
    }

    if let Some(birth_index) = birth_idx {
        scratch.enqueue_pos(index, birth_index);
    }
    let mut needs_must_pass = false;

    while let Some(pos_idx) = scratch.pop_min_rpo(index) {
        let position = index.positions[pos_idx as usize];
        let step = index.steps[pos_idx as usize];
        if step.authority_derivations.len() > 1 {
            needs_must_pass = true;
            for &target_idx in index.edge_targets_for(pos_idx as usize) {
                if target_idx != u32::MAX && Some(target_idx) != birth_idx {
                    scratch.push_must_seed(target_idx);
                }
            }
        }
        let needs_birth_insert = start == DescriptorStart::AfterDefinition && position == birth;
        let before = if scratch.pos_slots[pos_idx as usize].stamp == scratch.stamp {
            &scratch.pos_slots[pos_idx as usize].established
        } else {
            &LocSet::EMPTY
        };
        let masks = index.root_masks[pos_idx as usize];
        let mut after = if before.is_empty() {
            LocSet::EMPTY
        } else if (masks.definitions | masks.authority_derivations) == 0 {
            before.clone()
        } else if let LocSet::Small(bits) = *before
            && bits.is_power_of_two()
            && ((masks.definitions | masks.authority_derivations)
                & scratch.loc_table.loc_meta[bits.trailing_zeros() as usize].0)
                == 0
        {
            LocSet::Small(bits)
        } else {
            transport_authority_mask(
                index,
                pos_idx as usize,
                before,
                &mut scratch.loc_table,
                &mut scratch.candidates,
                cutoff,
                masks.definitions,
                masks.authority_derivations,
                invalidate_containers,
                true,
            )
        };
        if needs_birth_insert {
            after.insert(desc_id);
        }
        if after.is_empty() && !matches!(start, DescriptorStart::OnEdgeTo(_)) {
            continue;
        }
        let targets = index.edge_targets_for(pos_idx as usize);
        if let super::FlowSuccessors::Fallthrough(target) = step.flow_successors() {
            if target != birth
                && !same_block_max
                    .is_some_and(|(block, max_ord)| target.0 != block || target.1 > max_ord)
            {
                let edge_birth = start == DescriptorStart::OnEdgeTo(target) && position == birth;
                let mut kept = if after.is_empty() {
                    LocSet::EMPTY
                } else if cutoff.is_some() {
                    after.filter_bits(|id| !scratch.loc_table.stops_after(id, position))
                } else {
                    after.clone()
                };
                if edge_birth {
                    kept.insert(desc_id);
                }
                if !kept.is_empty() {
                    let target_idx = targets[0];
                    if target_idx != u32::MAX {
                        if index.pred_edges_for(target_idx as usize).len() > 1 {
                            needs_must_pass = true;
                            scratch.push_must_seed(target_idx);
                        }
                        if scratch.established_mut(target_idx).union_with(&kept) {
                            scratch.enqueue_pos(index, target_idx);
                        }
                    } else {
                        overflow_entry_mut(&mut overflow, target).union_with(&kept);
                    }
                }
            }
            continue;
        }
        for (edge, &target_idx) in step.successors.iter().zip(targets) {
            if edge.target == birth {
                continue;
            }
            if let Some((block, max_ord)) = same_block_max
                && (edge.target.0 != block || edge.target.1 > max_ord)
            {
                continue;
            }
            let edge_birth = start == DescriptorStart::OnEdgeTo(edge.target) && position == birth;
            if edge.is_plain_fallthrough() && !edge_birth {
                if after.is_empty() {
                    continue;
                }
                let kept = if cutoff.is_some() {
                    let filtered =
                        after.filter_bits(|id| !scratch.loc_table.stops_after(id, position));
                    if filtered.is_empty() {
                        continue;
                    }
                    filtered
                } else {
                    after.clone()
                };
                if target_idx != u32::MAX {
                    if index.pred_edges_for(target_idx as usize).len() > 1 {
                        needs_must_pass = true;
                        scratch.push_must_seed(target_idx);
                    }
                    if scratch.established_mut(target_idx).union_with(&kept) {
                        scratch.enqueue_pos(index, target_idx);
                    }
                } else {
                    overflow_entry_mut(&mut overflow, edge.target).union_with(&kept);
                }
                continue;
            }
            if !edge.effects.is_empty() || edge.bindings.len() > 1 {
                needs_must_pass = true;
                if target_idx != u32::MAX {
                    scratch.push_must_seed(target_idx);
                }
            }
            let mut transported = if after.is_empty() {
                LocSet::EMPTY
            } else {
                let filtered = if cutoff.is_some() {
                    after.filter_bits(|id| !scratch.loc_table.stops_after(id, position))
                } else {
                    after.clone()
                };
                if filtered.is_empty() {
                    LocSet::EMPTY
                } else if edge.effects.is_empty() && edge.bindings.is_empty() {
                    transport_edge_loc_set(
                        edge,
                        &scratch.loc_table.locs,
                        filtered,
                        invalidate_containers,
                    )
                } else if edge.effects.is_empty() {
                    transport_edge_with_bindings_loc_set(
                        edge,
                        &mut scratch.loc_table,
                        &mut scratch.candidates,
                        cutoff,
                        filtered,
                        invalidate_containers,
                        true,
                    )
                } else {
                    let set = filtered.to_flat_set(&scratch.loc_table.locs);
                    let moved = edge.transport_locations(&set, invalidate_containers, true);
                    let mut mask = LocSet::EMPTY;
                    for loc in moved {
                        let id = scratch.loc_table.intern(loc, cutoff);
                        mask.insert(id);
                    }
                    mask
                }
            };
            if edge_birth {
                transported.insert(desc_id);
            }
            if transported.is_empty() {
                continue;
            }
            if target_idx != u32::MAX {
                if index.pred_edges_for(target_idx as usize).len() > 1 {
                    needs_must_pass = true;
                    scratch.push_must_seed(target_idx);
                }
                if scratch.established_mut(target_idx).union_with(&transported) {
                    scratch.enqueue_pos(index, target_idx);
                }
            } else {
                overflow_entry_mut(&mut overflow, edge.target).union_with(&transported);
            }
        }
    }
    (desc_id, birth_idx, needs_must_pass, overflow)
}

fn run_must_refinement_pass(
    scratch: &mut TransportScratch,
    index: &FlowPredecessors<'_>,
    cutoff: Option<&DeadTailCutoff>,
    desc_id: u32,
    birth_index: Option<u32>,
    start: DescriptorStart,
    invalidate_containers: bool,
    mut on_first_change: impl FnMut(&TransportScratch),
) -> bool {
    let mut any_changed = false;
    for seed_index in 0..scratch.must_seeds.len() {
        let position_index = scratch.must_seeds[seed_index];
        if Some(position_index) != birth_index && !scratch.established_is_empty(position_index) {
            scratch.enqueue_pos(index, position_index);
        }
    }
    scratch.must_seeds.clear();
    while let Some(pos_idx) = scratch.pop_min_rpo(index) {
        let position = index.positions[pos_idx as usize];
        let predecessors = index.pred_edges_for(pos_idx as usize);
        // Fast exact-agreement check for single-location joins (e.g. a live
        // parameter or local passing untouched across an `if/else` diamond):
        // when every predecessor delivers the identical singleton bit unmodified,
        // `must` equals `may` with zero LocSet cloning or intersection.
        if !predecessors.is_empty()
            && scratch.pos_slots[pos_idx as usize].stamp == scratch.stamp
            && let LocSet::Small(existing_bits) = scratch.pos_slots[pos_idx as usize].established
            && existing_bits.is_power_of_two()
        {
            let single_id = existing_bits.trailing_zeros();
            let single_rbit = scratch.loc_table.loc_meta[single_id as usize].0;
            let all_agree = predecessors.iter().all(|&(pred_idx, edge)| {
                if edge.is_some_and(|edge| !edge.is_plain_fallthrough()) {
                    return false;
                }
                let pred_slot = &scratch.pos_slots[pred_idx as usize];
                if pred_slot.stamp != scratch.stamp
                    || !matches!(pred_slot.established, LocSet::Small(bits) if bits == existing_bits)
                {
                    return false;
                }
                let masks = index.root_masks[pred_idx as usize];
                if ((masks.definitions | masks.authority_derivations) & single_rbit) != 0 {
                    return false;
                }
                if cutoff.is_some()
                    && scratch
                        .loc_table
                        .stops_after(single_id, index.positions[pred_idx as usize])
                {
                    return false;
                }
                if Some(pred_idx) == birth_index
                    && desc_id != single_id
                    && (start == DescriptorStart::AfterDefinition
                        || start == DescriptorStart::OnEdgeTo(position))
                {
                    return false;
                }
                true
            });
            if all_agree {
                continue;
            }
        }
        let any_empty_pred = predecessors.is_empty()
            || predecessors.iter().any(|&(pred_idx, _)| {
                let has_birth = (start == DescriptorStart::AfterDefinition
                    && Some(pred_idx) == birth_index)
                    || (start == DescriptorStart::OnEdgeTo(position)
                        && Some(pred_idx) == birth_index);
                !has_birth && scratch.established_is_empty(pred_idx)
            });
        let current = if any_empty_pred {
            LocSet::EMPTY
        } else {
            let mut current: Option<LocSet> = None;
            for &(pred_idx, edge) in predecessors {
                let pred_pos = index.positions[pred_idx as usize];
                let before = if scratch.pos_slots[pred_idx as usize].stamp == scratch.stamp {
                    &scratch.pos_slots[pred_idx as usize].established
                } else {
                    &LocSet::EMPTY
                };
                let masks = index.root_masks[pred_idx as usize];
                let mut after = if before.is_empty() {
                    LocSet::EMPTY
                } else if (masks.definitions | masks.authority_derivations) == 0 {
                    before.clone()
                } else if let LocSet::Small(bits) = *before
                    && bits.is_power_of_two()
                    && ((masks.definitions | masks.authority_derivations)
                        & scratch.loc_table.loc_meta[bits.trailing_zeros() as usize].0)
                        == 0
                {
                    LocSet::Small(bits)
                } else {
                    transport_authority_mask(
                        index,
                        pred_idx as usize,
                        before,
                        &mut scratch.loc_table,
                        &mut scratch.candidates,
                        cutoff,
                        masks.definitions,
                        masks.authority_derivations,
                        invalidate_containers,
                        false,
                    )
                };
                if start == DescriptorStart::AfterDefinition && Some(pred_idx) == birth_index {
                    after.insert(desc_id);
                }
                let mut transported = if after.is_empty() {
                    LocSet::EMPTY
                } else {
                    match edge {
                        None => {
                            if cutoff.is_some() {
                                after.filter_bits(|id| !scratch.loc_table.stops_after(id, pred_pos))
                            } else {
                                after
                            }
                        }
                        Some(edge) if edge.is_plain_fallthrough() => {
                            if cutoff.is_some() {
                                after.filter_bits(|id| !scratch.loc_table.stops_after(id, pred_pos))
                            } else {
                                after
                            }
                        }
                        Some(edge) => {
                            let filtered = if cutoff.is_some() {
                                after.filter_bits(|id| !scratch.loc_table.stops_after(id, pred_pos))
                            } else {
                                after
                            };
                            if filtered.is_empty() {
                                LocSet::EMPTY
                            } else if edge.effects.is_empty() && edge.bindings.is_empty() {
                                transport_edge_loc_set(
                                    edge,
                                    &scratch.loc_table.locs,
                                    filtered,
                                    invalidate_containers,
                                )
                            } else if edge.effects.is_empty() {
                                transport_edge_with_bindings_loc_set(
                                    edge,
                                    &mut scratch.loc_table,
                                    &mut scratch.candidates,
                                    cutoff,
                                    filtered,
                                    invalidate_containers,
                                    false,
                                )
                            } else {
                                let set = filtered.to_flat_set(&scratch.loc_table.locs);
                                let moved =
                                    edge.transport_locations(&set, invalidate_containers, false);
                                let mut mask = LocSet::EMPTY;
                                for loc in moved {
                                    let id = scratch.loc_table.intern(loc, cutoff);
                                    mask.insert(id);
                                }
                                mask
                            }
                        }
                    }
                };
                if start == DescriptorStart::OnEdgeTo(position) && Some(pred_idx) == birth_index {
                    transported.insert(desc_id);
                }
                match &mut current {
                    None => current = Some(transported),
                    Some(existing) => existing.intersect_with(&transported),
                }
                if current.as_ref().is_some_and(LocSet::is_empty) {
                    break;
                }
            }
            current.unwrap_or(LocSet::EMPTY)
        };
        let differs = {
            let slot = &scratch.pos_slots[pos_idx as usize];
            if slot.stamp != scratch.stamp {
                !current.is_empty()
            } else {
                slot.established != current
            }
        };
        if differs {
            if !any_changed {
                on_first_change(scratch);
                any_changed = true;
            }
            let _ = scratch.set_established(pos_idx, current);
            for &target_idx in index.edge_targets_for(pos_idx as usize) {
                if target_idx != u32::MAX
                    && Some(target_idx) != birth_index
                    && !scratch.established_is_empty(target_idx)
                {
                    scratch.enqueue_pos(index, target_idx);
                }
            }
        }
    }
    any_changed
}

fn transported_locations_compact_with_scratch(
    scratch: &mut TransportScratch,
    index: &FlowPredecessors<'_>,
    cutoff: Option<&DeadTailCutoff>,
    same_block_max: Option<DescriptorPosition>,
    birth: DescriptorPosition,
    descriptor: &DescriptorLocation,
    start: DescriptorStart,
    invalidate_containers: bool,
    include_surviving: bool,
) -> (CompactLocations, Option<CompactLocations>) {
    let (desc_id, birth_idx, needs_must_pass, overflow) = run_forward_may_pass(
        scratch,
        index,
        cutoff,
        same_block_max,
        birth,
        descriptor,
        start,
        invalidate_containers,
    );
    // When no join or multi-derivation step was reached, `may` and `must`
    // coincide, so we skip the refinement pass and return the `may` sets directly.
    if !needs_must_pass {
        return (take_compact_loc_sets(scratch, overflow), None);
    }
    let mut surviving = None;
    run_must_refinement_pass(
        scratch,
        index,
        cutoff,
        desc_id,
        birth_idx,
        start,
        invalidate_containers,
        |before_mutation| {
            if include_surviving {
                surviving = Some(snapshot_compact_loc_sets(before_mutation, &overflow));
            }
        },
    );
    (take_compact_loc_sets(scratch, overflow), surviving)
}

fn transported_locations_with_scratch(
    scratch: &mut TransportScratch,
    steps: &impl DescriptorSteps,
    index: &FlowPredecessors<'_>,
    cutoff: Option<&DeadTailCutoff>,
    same_block_max: Option<DescriptorPosition>,
    birth: DescriptorPosition,
    descriptor: &DescriptorLocation,
    start: DescriptorStart,
    invalidate_containers: bool,
    pad_empty_positions: bool,
    surviving: Option<&mut LocationsByPosition>,
) -> LocationsByPosition {
    let (desc_id, birth_idx, needs_must_pass, overflow) = run_forward_may_pass(
        scratch,
        index,
        cutoff,
        same_block_max,
        birth,
        descriptor,
        start,
        invalidate_containers,
    );
    // When no join or multi-derivation step was reached, `may` and `must`
    // coincide, so we skip the refinement pass and return the `may` sets directly.
    if !needs_must_pass {
        let authorized =
            materialize_loc_sets(index, scratch, &overflow, steps, pad_empty_positions);
        if let Some(surviving) = surviving {
            *surviving = authorized.clone();
        }
        return authorized;
    }
    let mut materialized_surviving = None;
    let wants_surviving = surviving.is_some();
    let changed = run_must_refinement_pass(
        scratch,
        index,
        cutoff,
        desc_id,
        birth_idx,
        start,
        invalidate_containers,
        |before_mutation| {
            if wants_surviving {
                materialized_surviving = Some(materialize_loc_sets(
                    index,
                    before_mutation,
                    &overflow,
                    steps,
                    pad_empty_positions,
                ));
            }
        },
    );
    let authorized = materialize_loc_sets(index, scratch, &overflow, steps, pad_empty_positions);
    if let Some(surviving) = surviving {
        *surviving = if changed {
            materialized_surviving.expect("lazy surviving snapshot captured before mutation")
        } else {
            authorized.clone()
        };
    }
    authorized
}

pub(super) fn transport_authority<'locations>(
    before: &FlatIdSet<DescriptorLocation>,
    definitions: &[DescriptorLocation],
    derivations: impl Clone
    + Iterator<
        Item = (
            &'locations DescriptorLocation,
            &'locations DescriptorLocation,
        ),
    >,
    invalidate_containers: bool,
    may: bool,
) -> FlatIdSet<DescriptorLocation> {
    let mut after = before
        .iter()
        .filter(|location| {
            !definitions.iter().any(|definition| {
                definition.contains(location)
                    || (invalidate_containers && location.contains(definition))
            })
        })
        .cloned()
        .collect::<FlatIdSet<_>>();
    if may {
        // Every candidate derived from `before` already has at least one source
        // in `before`, so insert directly without re-scanning `derivations`.
        for location in before {
            for (source, destination) in derivations.clone() {
                if let Some(candidate) = location.transported(source, destination) {
                    after.insert(candidate);
                }
            }
        }
        return after;
    }
    let mut candidates = before
        .iter()
        .flat_map(|location| {
            derivations
                .clone()
                .filter_map(move |(source, destination)| location.transported(source, destination))
        })
        .collect::<Vec<_>>();
    if candidates.len() > 1 && !candidates.windows(2).all(|pair| pair[0] < pair[1]) {
        if !candidates.is_sorted() {
            candidates.sort_unstable();
        }
        candidates.dedup();
    }
    for candidate in candidates {
        let mut any_source = false;
        let mut all_present = true;
        for (source, destination) in derivations.clone() {
            if let Some(reverse_source) = candidate.transported(destination, source) {
                any_source = true;
                if !before.contains(&reverse_source) {
                    all_present = false;
                    break;
                }
            }
        }
        if any_source && all_present {
            after.insert(candidate);
        }
    }
    after
}

pub(super) fn transport_authority_slice<'locations>(
    before: &[DescriptorLocation],
    definitions: &[DescriptorLocation],
    derivations: impl Clone
    + Iterator<
        Item = (
            &'locations DescriptorLocation,
            &'locations DescriptorLocation,
        ),
    >,
    invalidate_containers: bool,
    may: bool,
) -> Vec<DescriptorLocation> {
    let mut after: Vec<DescriptorLocation> = before
        .iter()
        .filter(|location| {
            !definitions.iter().any(|definition| {
                definition.contains(location)
                    || (invalidate_containers && location.contains(definition))
            })
        })
        .cloned()
        .collect();
    let initial_len = after.len();
    if may {
        for location in before {
            for (source, destination) in derivations.clone() {
                if let Some(candidate) = location.transported(source, destination) {
                    after.push(candidate);
                }
            }
        }
        if after.len() > initial_len
            && after.len() > 1
            && !after.windows(2).all(|pair| pair[0] < pair[1])
        {
            if !after.is_sorted() {
                after.sort_unstable();
            }
            after.dedup();
        }
        return after;
    }
    let mut candidates = before
        .iter()
        .flat_map(|location| {
            derivations
                .clone()
                .filter_map(move |(source, destination)| location.transported(source, destination))
        })
        .collect::<Vec<_>>();
    if candidates.len() > 1 && !candidates.windows(2).all(|pair| pair[0] < pair[1]) {
        if !candidates.is_sorted() {
            candidates.sort_unstable();
        }
        candidates.dedup();
    }
    for candidate in candidates {
        let mut any_source = false;
        let mut all_present = true;
        for (source, destination) in derivations.clone() {
            if let Some(reverse_source) = candidate.transported(destination, source) {
                any_source = true;
                if before.binary_search(&reverse_source).is_err() {
                    all_present = false;
                    break;
                }
            }
        }
        if any_source && all_present {
            after.push(candidate);
        }
    }
    if after.len() > initial_len
        && after.len() > 1
        && !after.windows(2).all(|pair| pair[0] < pair[1])
    {
        if !after.is_sorted() {
            after.sort_unstable();
        }
        after.dedup();
    }
    after
}

#[cfg(test)]
mod slice_transport_tests {
    use super::{DescriptorLocation, FlatIdSet, transport_authority, transport_authority_slice};
    use semantic_vocabulary::PlaceId;

    #[test]
    fn transport_authority_slice_matches_btree_transport() {
        let p1 = DescriptorLocation::whole(PlaceId::new(1).expect("place 1"));
        let p2 = DescriptorLocation::whole(PlaceId::new(2).expect("place 2"));
        let p3 = DescriptorLocation::whole(PlaceId::new(3).expect("place 3"));
        let p4 = DescriptorLocation::whole(PlaceId::new(4).expect("place 4"));

        let before_vec = vec![p1.clone(), p2.clone()];
        let before_set: FlatIdSet<_> = before_vec.iter().cloned().collect();
        let definitions = vec![p1.clone()];
        let derivations = [
            (p1.clone(), p3.clone()),
            (p2.clone(), p3.clone()),
            (p2.clone(), p4.clone()),
            (p4.clone(), p4.clone()),
        ];

        for invalidate_containers in [false, true] {
            for may in [false, true] {
                let expected: Vec<_> = transport_authority(
                    &before_set,
                    &definitions,
                    derivations.iter().map(|(s, d)| (s, d)),
                    invalidate_containers,
                    may,
                )
                .into_iter()
                .collect();
                let actual = transport_authority_slice(
                    &before_vec,
                    &definitions,
                    derivations.iter().map(|(s, d)| (s, d)),
                    invalidate_containers,
                    may,
                );
                assert_eq!(actual, expected);
            }
        }
    }

    #[test]
    fn lazy_surviving_and_single_bit_join_agreement_match_full_must_pass() {
        use super::super::lifetimes::FlowPredecessors;
        use super::super::live_positions::DescriptorStart;
        use super::super::{DescriptorFlowEdge, DescriptorFlowStep};
        use super::transported_locations_compact_with_predecessors;
        use crate::descriptor_results::FlatIdMap;
        use semantic_vocabulary::BlockId;

        let block = |raw| BlockId::new(raw).expect("block");
        let place1 = DescriptorLocation::whole(PlaceId::new(1).expect("place 1"));
        let fallthrough = |target| DescriptorFlowEdge {
            edge: None,
            target,
            borrowed_header_ends: std::sync::Arc::from([]),
            definitions: Vec::new(),
            effects: Vec::new(),
            parameters: Vec::new(),
            bindings: Vec::new(),
        };

        // Positive case: diamond where `place1` passes untouched across both
        // arms -> `must == may`, lazy surviving stays `None`, join retains `place1`.
        let mut agreeing_flow = FlatIdMap::new();
        agreeing_flow.insert(
            (block(1), 0),
            DescriptorFlowStep {
                successors: vec![fallthrough((block(2), 0)), fallthrough((block(3), 0))],
                ..DescriptorFlowStep::default()
            },
        );
        agreeing_flow.insert(
            (block(2), 0),
            DescriptorFlowStep {
                successors: vec![fallthrough((block(4), 0))],
                ..DescriptorFlowStep::default()
            },
        );
        agreeing_flow.insert(
            (block(3), 0),
            DescriptorFlowStep {
                successors: vec![fallthrough((block(4), 0))],
                ..DescriptorFlowStep::default()
            },
        );
        agreeing_flow.insert((block(4), 0), DescriptorFlowStep::default());
        let agreeing_index = FlowPredecessors::new(&agreeing_flow);
        let (authorized, surviving) = transported_locations_compact_with_predecessors(
            &agreeing_index,
            None,
            None,
            (block(1), 0),
            &place1,
            DescriptorStart::AtEntry,
            false,
            true,
        );
        assert!(
            surviving.is_none(),
            "agreeing diamond should avoid cloning a distinct surviving snapshot"
        );
        let join_pos = agreeing_index.position_index((block(4), 0)).expect("join");
        assert!(
            authorized
                .set_at_pos(join_pos)
                .is_some_and(|set| set.contains(0))
        );

        // Negative case: one diamond arm overwrites `place1` -> `must` drops
        // `place1` at the join while lazy `surviving` captures the pre-mutation
        // `may` set showing `place1` still survives on the other arm.
        let mut disagreeing_flow = agreeing_flow;
        disagreeing_flow
            .get_mut(&(block(3), 0))
            .expect("arm 3")
            .definitions
            .push(place1.clone());
        let disagreeing_index = FlowPredecessors::new(&disagreeing_flow);
        let (authorized, surviving) = transported_locations_compact_with_predecessors(
            &disagreeing_index,
            None,
            None,
            (block(1), 0),
            &place1,
            DescriptorStart::AtEntry,
            false,
            true,
        );
        let join_pos = disagreeing_index
            .position_index((block(4), 0))
            .expect("join");
        assert!(
            authorized.set_at_pos(join_pos).is_none(),
            "disagreeing diamond must drop must-authority at the join"
        );
        let surviving = surviving.expect("disagreeing diamond must capture surviving snapshot");
        assert!(
            surviving
                .set_at_pos(join_pos)
                .is_some_and(|set| set.contains(0)),
            "surviving snapshot must preserve may-authority from the unkilled arm"
        );
    }
}
