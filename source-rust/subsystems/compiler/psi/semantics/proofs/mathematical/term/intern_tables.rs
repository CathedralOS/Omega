use super::{BinaryInternTable, TermHandle, TermInternTable};

const RETAINED_INTERN_SLOTS: usize = 131_072;

#[inline]
pub(super) const fn intern_tag(hash: u64) -> u32 {
    ((hash >> 32) as u32) | 1
}

impl TermInternTable {
    /// Exact-fit read-only table for frozen prefixes (`<= 75%` load, never grown).
    pub(super) fn with_frozen_capacity(expected_entries: usize) -> Self {
        if expected_entries == 0 {
            return Self::default();
        }
        let min_slots = expected_entries.saturating_mul(4).div_ceil(3).max(64);
        let cap = min_slots.next_power_of_two();
        Self {
            slots: vec![[0u32; 2]; cap],
            len: 0,
            dirty: Vec::new(),
            dirty_limit: 0,
        }
    }

    pub(super) fn insert_unique_frozen(&mut self, hash: u64, index: u32) {
        let mask = self.slots.len() - 1;
        let tag = intern_tag(hash);
        let mut slot_pos = (hash as usize) & mask;
        loop {
            if self.slots[slot_pos][0] == 0 {
                self.slots[slot_pos] = [tag, index];
                self.len += 1;
                return;
            }
            slot_pos = (slot_pos + 1) & mask;
        }
    }

    #[inline]
    fn record_dirty(&mut self, pos: usize) {
        if self.dirty.len() < self.dirty_limit {
            self.dirty.push(pos as u32);
        } else if self.dirty_limit != 0 {
            self.dirty_limit = 0;
        }
    }

    #[inline]
    pub(super) fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub(super) fn find(
        &self,
        hash: u64,
        mut matches: impl FnMut(u32) -> bool,
    ) -> Option<TermHandle> {
        if self.slots.is_empty() {
            return None;
        }
        let mask = self.slots.len() - 1;
        let tag = intern_tag(hash);
        let mut slot_pos = (hash as usize) & mask;
        loop {
            let [slot_tag, slot_index] = self.slots[slot_pos];
            if slot_tag == 0 {
                return None;
            }
            if slot_tag == tag && matches(slot_index) {
                return Some(TermHandle::from_parts(slot_index, 1));
            }
            slot_pos = (slot_pos + 1) & mask;
        }
    }

    /// Probes the table once, returning `Ok(handle)` on a hit or `Err(Some(pos))`
    /// with the exact empty slot ready for direct insertion when no grow is needed.
    #[inline]
    pub(super) fn find_or_slot(
        &self,
        hash: u64,
        mut matches: impl FnMut(u32) -> bool,
    ) -> Result<TermHandle, Option<usize>> {
        if self.slots.is_empty() {
            return Err(None);
        }
        let mask = self.slots.len() - 1;
        let tag = intern_tag(hash);
        let mut slot_pos = (hash as usize) & mask;
        loop {
            let [slot_tag, slot_index] = self.slots[slot_pos];
            if slot_tag == 0 {
                let fits = (self.len + 1) * 10 <= self.slots.len() * 7;
                return Err(fits.then_some(slot_pos));
            }
            if slot_tag == tag && matches(slot_index) {
                return Ok(TermHandle::from_parts(slot_index, 1));
            }
            slot_pos = (slot_pos + 1) & mask;
        }
    }

    #[inline]
    pub(super) fn insert_at_or_grow(
        &mut self,
        hash: u64,
        index: u32,
        empty_slot: Option<usize>,
        hash_of_index: impl FnMut(u32) -> u64,
    ) {
        if let Some(slot_pos) = empty_slot {
            debug_assert!(self.slots[slot_pos][0] == 0);
            self.slots[slot_pos] = [intern_tag(hash), index];
            self.len += 1;
            self.record_dirty(slot_pos);
        } else {
            self.insert_unique_cold(hash, index, hash_of_index);
        }
    }

    #[cold]
    #[inline(never)]
    fn insert_unique_cold(&mut self, hash: u64, index: u32, hash_of_index: impl FnMut(u32) -> u64) {
        self.insert_unique(hash, index, hash_of_index);
    }

    #[inline]
    pub(super) fn insert_unique(
        &mut self,
        hash: u64,
        index: u32,
        hash_of_index: impl FnMut(u32) -> u64,
    ) {
        if self.slots.is_empty() || (self.len + 1) * 10 > self.slots.len() * 7 {
            self.grow(hash_of_index);
        }
        let mask = self.slots.len() - 1;
        let tag = intern_tag(hash);
        let mut slot_pos = (hash as usize) & mask;
        loop {
            if self.slots[slot_pos][0] == 0 {
                self.slots[slot_pos] = [tag, index];
                self.len += 1;
                self.record_dirty(slot_pos);
                return;
            }
            slot_pos = (slot_pos + 1) & mask;
        }
    }

    #[cold]
    #[inline(never)]
    fn grow(&mut self, mut hash_of_index: impl FnMut(u32) -> u64) {
        let new_cap = if self.slots.is_empty() {
            64
        } else {
            self.slots.len() * 2
        };
        let mask = new_cap - 1;
        let mut next = vec![[0u32; 2]; new_cap];
        for &slot in &self.slots {
            if slot[0] == 0 {
                continue;
            }
            let hash = hash_of_index(slot[1]);
            let mut slot_pos = (hash as usize) & mask;
            while next[slot_pos][0] != 0 {
                slot_pos = (slot_pos + 1) & mask;
            }
            next[slot_pos] = slot;
        }
        self.slots = next;
        self.dirty.clear();
        self.dirty_limit = 0;
    }

    #[inline]
    pub(super) fn clear_retain_capacity(&mut self) {
        if self.slots.len() > RETAINED_INTERN_SLOTS {
            self.slots = Vec::new();
            self.len = 0;
            self.dirty = Vec::new();
            self.dirty_limit = 0;
            return;
        }
        if self.len != 0 {
            if self.dirty_limit != 0 {
                for &slot_pos in &self.dirty {
                    self.slots[slot_pos as usize] = [0u32; 2];
                }
            } else {
                self.slots.fill([0u32; 2]);
            }
            self.len = 0;
            self.dirty.clear();
            self.dirty_limit = if self.slots.len() > 128 {
                self.slots.len() / 8
            } else {
                0
            };
        }
    }

    pub(super) fn iter_indices(&self) -> impl Iterator<Item = u32> + '_ {
        self.slots
            .iter()
            .filter(|slot| slot[0] != 0)
            .map(|slot| slot[1])
    }
}

pub(super) const BINARY_KIND_APPLY: u32 = 0;
pub(super) const BINARY_KIND_PI: u32 = 1;
pub(super) const BINARY_KIND_LAMBDA: u32 = 2;
pub(super) const BINARY_KIND_REFL: u32 = 3;
pub(super) const BINARY_KIND_SIGMA: u32 = 4;
pub(super) const BINARY_KIND_PAIR: u32 = 5;
pub(super) const BINARY_KIND_SHIFT: u32 = 29;
pub(super) const BINARY_RESULT_MASK: u32 = (1u32 << BINARY_KIND_SHIFT) - 1;

#[inline]
pub(super) const fn pack_binary_slot(kind: u32, first: u32, second: u32, result: u32) -> [u32; 3] {
    [
        first,
        second,
        (kind << BINARY_KIND_SHIFT) | (result & BINARY_RESULT_MASK),
    ]
}

#[inline]
pub(super) const fn binary_slot_kind(slot: [u32; 3]) -> u32 {
    slot[2] >> BINARY_KIND_SHIFT
}

#[inline]
pub(super) const fn binary_slot_result(slot: [u32; 3]) -> u32 {
    slot[2] & BINARY_RESULT_MASK
}

const BINARY_KIND_HASH: [u64; 6] = [
    0,
    0x9e37_79b9_7f4a_7c15,
    0x9e37_79b9_7f4a_7c15u64.wrapping_mul(2),
    0x9e37_79b9_7f4a_7c15u64.wrapping_mul(3),
    0x9e37_79b9_7f4a_7c15u64.wrapping_mul(4),
    0x9e37_79b9_7f4a_7c15u64.wrapping_mul(5),
];

#[inline]
pub(super) const fn hash_binary_key(kind: u32, first: u32, second: u32) -> usize {
    let mut hash_state =
        ((first as u64) | ((second as u64) << 32)) ^ BINARY_KIND_HASH[kind as usize];
    hash_state ^= hash_state >> 30;
    hash_state = hash_state.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    hash_state ^= hash_state >> 27;
    hash_state as usize
}

impl BinaryInternTable {
    /// Exact-fit read-only table for frozen prefixes (`<= 75%` load, never grown).
    pub(super) fn with_frozen_capacity(expected_entries: usize) -> Self {
        if expected_entries == 0 {
            return Self::default();
        }
        let min_slots = expected_entries.saturating_mul(4).div_ceil(3).max(64);
        let cap = min_slots.next_power_of_two();
        Self {
            slots: vec![[0u32; 3]; cap],
            len: 0,
            dirty: Vec::new(),
            dirty_limit: 0,
        }
    }

    pub(super) fn insert_unique_frozen(&mut self, kind: u32, first: u32, second: u32, result: u32) {
        let mask = self.slots.len() - 1;
        let mut slot_pos = hash_binary_key(kind, first, second) & mask;
        loop {
            if self.slots[slot_pos][0] == 0 {
                self.slots[slot_pos] = pack_binary_slot(kind, first, second, result);
                self.len += 1;
                return;
            }
            slot_pos = (slot_pos + 1) & mask;
        }
    }

    #[inline]
    fn record_dirty(&mut self, pos: usize) {
        if self.dirty.len() < self.dirty_limit {
            self.dirty.push(pos as u32);
        } else if self.dirty_limit != 0 {
            self.dirty_limit = 0;
        }
    }

    #[inline]
    pub(super) fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub(super) fn find_with_hash(
        &self,
        hash: usize,
        kind: u32,
        first: u32,
        second: u32,
    ) -> Option<TermHandle> {
        let slots = self.slots.as_slice();
        if slots.is_empty() {
            return None;
        }
        let mask = slots.len() - 1;
        let mut slot_pos = hash & mask;
        loop {
            let slot = slots[slot_pos];
            if slot[0] == 0 {
                return None;
            }
            if slot[0] == first && slot[1] == second && binary_slot_kind(slot) == kind {
                return Some(TermHandle::from_parts(binary_slot_result(slot), 1));
            }
            slot_pos = (slot_pos + 1) & mask;
        }
    }

    #[inline]
    pub(super) fn find_or_slot_with_hash(
        &self,
        hash: usize,
        kind: u32,
        first: u32,
        second: u32,
    ) -> Result<TermHandle, Option<usize>> {
        let slots = self.slots.as_slice();
        if slots.is_empty() {
            return Err(None);
        }
        let mask = slots.len() - 1;
        let mut slot_pos = hash & mask;
        loop {
            let slot = slots[slot_pos];
            if slot[0] == 0 {
                let fits = (self.len + 1) * 2 <= slots.len();
                return Err(fits.then_some(slot_pos));
            }
            if slot[0] == first && slot[1] == second && binary_slot_kind(slot) == kind {
                return Ok(TermHandle::from_parts(binary_slot_result(slot), 1));
            }
            slot_pos = (slot_pos + 1) & mask;
        }
    }

    #[inline]
    pub(super) fn insert_at_or_grow_with_hash(
        &mut self,
        hash: usize,
        kind: u32,
        first: u32,
        second: u32,
        result: u32,
        empty_slot: Option<usize>,
    ) {
        if let Some(slot_pos) = empty_slot {
            debug_assert!(self.slots[slot_pos][0] == 0);
            self.slots[slot_pos] = pack_binary_slot(kind, first, second, result);
            self.len += 1;
            self.record_dirty(slot_pos);
        } else {
            self.insert_unique_cold_with_hash(hash, kind, first, second, result);
        }
    }

    #[cold]
    #[inline(never)]
    fn insert_unique_cold_with_hash(
        &mut self,
        hash: usize,
        kind: u32,
        first: u32,
        second: u32,
        result: u32,
    ) {
        self.insert_unique_with_hash(hash, kind, first, second, result);
    }

    #[inline]
    fn insert_unique_with_hash(
        &mut self,
        hash: usize,
        kind: u32,
        first: u32,
        second: u32,
        result: u32,
    ) {
        if self.slots.is_empty() || (self.len + 1) * 2 > self.slots.len() {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut slot_pos = hash & mask;
        loop {
            if self.slots[slot_pos][0] == 0 {
                self.slots[slot_pos] = pack_binary_slot(kind, first, second, result);
                self.len += 1;
                self.record_dirty(slot_pos);
                return;
            }
            slot_pos = (slot_pos + 1) & mask;
        }
    }

    #[cold]
    #[inline(never)]
    fn grow(&mut self) {
        let new_cap = if self.slots.is_empty() {
            64
        } else {
            self.slots.len() * 2
        };
        let mask = new_cap - 1;
        let mut next = vec![[0u32; 3]; new_cap];
        for &slot in &self.slots {
            if slot[0] == 0 {
                continue;
            }
            let mut slot_pos = hash_binary_key(binary_slot_kind(slot), slot[0], slot[1]) & mask;
            while next[slot_pos][0] != 0 {
                slot_pos = (slot_pos + 1) & mask;
            }
            next[slot_pos] = slot;
        }
        self.slots = next;
        self.dirty.clear();
        self.dirty_limit = 0;
    }

    #[inline]
    pub(super) fn clear_retain_capacity(&mut self) {
        if self.slots.len() > RETAINED_INTERN_SLOTS {
            self.slots = Vec::new();
            self.len = 0;
            self.dirty = Vec::new();
            self.dirty_limit = 0;
            return;
        }
        if self.len != 0 {
            if self.dirty_limit != 0 {
                for &slot_pos in &self.dirty {
                    self.slots[slot_pos as usize] = [0u32; 3];
                }
            } else {
                self.slots.fill([0u32; 3]);
            }
            self.len = 0;
            self.dirty.clear();
            self.dirty_limit = if self.slots.len() > 128 {
                self.slots.len() / 8
            } else {
                0
            };
        }
    }

    pub(super) fn iter_slots(&self) -> impl Iterator<Item = [u32; 3]> + '_ {
        self.slots.iter().copied().filter(|slot| slot[0] != 0)
    }
}
