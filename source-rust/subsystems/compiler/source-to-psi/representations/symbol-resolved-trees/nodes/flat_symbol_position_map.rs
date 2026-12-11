//! Compact zero-allocation-when-empty open-addressed map keyed by [`SymbolHandle`]
//! with 4-byte bucket indices and backward-shift deletion.

use std::hash::BuildHasher;
use symbols::SymbolHandle;

const EMPTY_BUCKET: u32 = u32::MAX;
const INITIAL_BUCKET_CAPACITY: usize = 8;

#[derive(Clone)]
pub(crate) struct FlatSymbolPositionMap<V> {
    entries: Vec<(SymbolHandle, V)>,
    buckets: Vec<u32>,
}

impl<V> Default for FlatSymbolPositionMap<V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<V> FlatSymbolPositionMap<V> {
    pub(crate) const fn new() -> Self {
        Self {
            entries: Vec::new(),
            buckets: Vec::new(),
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub(crate) fn clear(&mut self) {
        self.entries.clear();
        self.buckets.fill(EMPTY_BUCKET);
    }

    #[inline]
    fn hash_symbol(symbol: SymbolHandle) -> usize {
        arena::BuildIndexHasher.hash_one(symbol) as usize
    }

    pub(crate) fn reserve(&mut self, additional: usize) {
        if additional == 0 {
            return;
        }
        let target_entry_count = self.entries.len().saturating_add(additional);
        self.entries.reserve(additional);
        let required_buckets = required_buckets_for_entries(target_entry_count);
        if required_buckets > self.buckets.len() {
            self.rehash(required_buckets);
        }
    }

    pub(crate) fn get(&self, symbol: SymbolHandle) -> Option<&V> {
        let slot_index = self.find_slot(symbol)?;
        let entry_index = self.buckets[slot_index] as usize;
        Some(&self.entries[entry_index].1)
    }

    pub(crate) fn get_mut(&mut self, symbol: SymbolHandle) -> Option<&mut V> {
        let slot_index = self.find_slot(symbol)?;
        let entry_index = self.buckets[slot_index] as usize;
        Some(&mut self.entries[entry_index].1)
    }

    pub(crate) fn insert(&mut self, symbol: SymbolHandle, value: V) {
        self.ensure_capacity_for_insert();
        let bucket_mask = self.buckets.len() - 1;
        let mut slot_index = Self::hash_symbol(symbol) & bucket_mask;
        loop {
            let entry_index = self.buckets[slot_index];
            if entry_index == EMPTY_BUCKET {
                let next_entry_index =
                    u32::try_from(self.entries.len()).expect("flat symbol position map overflow");
                self.entries.push((symbol, value));
                self.buckets[slot_index] = next_entry_index;
                return;
            }
            let (existing_symbol, existing_value) = &mut self.entries[entry_index as usize];
            if *existing_symbol == symbol {
                *existing_value = value;
                return;
            }
            slot_index = (slot_index + 1) & bucket_mask;
        }
    }

    pub(crate) fn remove(&mut self, symbol: SymbolHandle) -> Option<V> {
        let slot_index = self.find_slot(symbol)?;
        let entry_index = self.buckets[slot_index] as usize;
        self.backward_shift_delete(slot_index);
        let (_, removed_value) = self.entries.swap_remove(entry_index);
        let moved_from_index = self.entries.len();
        if entry_index < moved_from_index {
            let moved_slot = self
                .find_slot_by_entry_index(moved_from_index as u32, self.entries[entry_index].0)
                .expect("moved symbol position entry must exist in buckets");
            self.buckets[moved_slot] = entry_index as u32;
        }
        Some(removed_value)
    }

    fn find_slot(&self, symbol: SymbolHandle) -> Option<usize> {
        if self.buckets.is_empty() {
            return None;
        }
        let bucket_mask = self.buckets.len() - 1;
        let mut slot_index = Self::hash_symbol(symbol) & bucket_mask;
        loop {
            let entry_index = self.buckets[slot_index];
            if entry_index == EMPTY_BUCKET {
                return None;
            }
            if self.entries[entry_index as usize].0 == symbol {
                return Some(slot_index);
            }
            slot_index = (slot_index + 1) & bucket_mask;
        }
    }

    fn find_slot_by_entry_index(
        &self,
        target_entry_index: u32,
        symbol: SymbolHandle,
    ) -> Option<usize> {
        let bucket_mask = self.buckets.len() - 1;
        let mut slot_index = Self::hash_symbol(symbol) & bucket_mask;
        loop {
            let entry_index = self.buckets[slot_index];
            if entry_index == EMPTY_BUCKET {
                return None;
            }
            if entry_index == target_entry_index {
                return Some(slot_index);
            }
            slot_index = (slot_index + 1) & bucket_mask;
        }
    }

    fn backward_shift_delete(&mut self, removed_slot_index: usize) {
        let bucket_mask = self.buckets.len() - 1;
        let mut hole_slot_index = removed_slot_index;
        let mut scan_slot_index = (hole_slot_index + 1) & bucket_mask;
        loop {
            let candidate_entry_index = self.buckets[scan_slot_index];
            if candidate_entry_index == EMPTY_BUCKET {
                self.buckets[hole_slot_index] = EMPTY_BUCKET;
                return;
            }
            let ideal_slot_index =
                Self::hash_symbol(self.entries[candidate_entry_index as usize].0) & bucket_mask;
            let distance_to_hole = hole_slot_index.wrapping_sub(ideal_slot_index) & bucket_mask;
            let distance_to_scan = scan_slot_index.wrapping_sub(ideal_slot_index) & bucket_mask;
            if distance_to_hole < distance_to_scan {
                self.buckets[hole_slot_index] = candidate_entry_index;
                hole_slot_index = scan_slot_index;
            }
            scan_slot_index = (scan_slot_index + 1) & bucket_mask;
        }
    }

    fn ensure_capacity_for_insert(&mut self) {
        if self.buckets.is_empty() || (self.entries.len() + 1) * 10 >= self.buckets.len() * 7 {
            let next_capacity = (self.buckets.len() * 2).max(INITIAL_BUCKET_CAPACITY);
            self.rehash(next_capacity);
        }
    }

    fn rehash(&mut self, next_bucket_capacity: usize) {
        debug_assert!(next_bucket_capacity.is_power_of_two());
        let mut next_buckets = vec![EMPTY_BUCKET; next_bucket_capacity];
        let bucket_mask = next_bucket_capacity - 1;
        for (entry_index, &(symbol, _)) in self.entries.iter().enumerate() {
            let mut slot_index = Self::hash_symbol(symbol) & bucket_mask;
            while next_buckets[slot_index] != EMPTY_BUCKET {
                slot_index = (slot_index + 1) & bucket_mask;
            }
            next_buckets[slot_index] = entry_index as u32;
        }
        self.buckets = next_buckets;
    }
}

fn required_buckets_for_entries(entry_count: usize) -> usize {
    if entry_count == 0 {
        return 0;
    }
    let min_buckets = entry_count
        .saturating_mul(10)
        .div_ceil(7)
        .max(INITIAL_BUCKET_CAPACITY);
    min_buckets.next_power_of_two()
}
