//! Insertion-ordered entry vector with lazy open-addressing slot promotion.
//!
//! Small tables (`len <= 16`) store only dense `entries` and parallel `hashes`
//! and scan linearly with zero slot allocation. Once an entry pushes the length
//! past 16, the table promotes to a power-of-two linear-probing slot array
//! storing dense `u32` entry indices (`u32::MAX` marks vacant slots) and doubles
//! whenever load would exceed 50%.

const INLINE_LIMIT: usize = 16;
const EMPTY_SLOT: u32 = u32::MAX;
const INITIAL_SLOT_CAPACITY: usize = 64; // ((INLINE_LIMIT * 2).next_power_of_two() * 2)

#[derive(Debug, Clone)]
pub struct InlineProbeTable<T> {
    entries: Vec<T>,
    hashes: Vec<u64>,
    slots: Option<Box<[u32]>>,
}

impl<T> Default for InlineProbeTable<T> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<T: PartialEq> PartialEq for InlineProbeTable<T> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.entries == other.entries
    }
}

impl<T: Eq> Eq for InlineProbeTable<T> {}

impl<T> InlineProbeTable<T> {
    #[inline]
    pub const fn new() -> Self {
        Self {
            entries: Vec::new(),
            hashes: Vec::new(),
            slots: None,
        }
    }

    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            entries: Vec::with_capacity(capacity),
            hashes: Vec::with_capacity(capacity),
            slots: None,
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    #[inline]
    pub fn is_promoted(&self) -> bool {
        self.slots.is_some()
    }

    #[inline]
    pub fn as_slice(&self) -> &[T] {
        &self.entries
    }

    #[inline]
    pub fn as_mut_slice(&mut self) -> &mut [T] {
        &mut self.entries
    }

    #[inline]
    pub fn iter(&self) -> std::slice::Iter<'_, T> {
        self.entries.iter()
    }

    #[inline]
    pub fn iter_mut(&mut self) -> std::slice::IterMut<'_, T> {
        self.entries.iter_mut()
    }

    #[inline]
    pub fn into_vec(self) -> Vec<T> {
        self.entries
    }

    #[inline]
    pub fn get_by_index(&self, entry_index: usize) -> Option<&T> {
        self.entries.get(entry_index)
    }

    #[inline]
    pub fn get_by_index_mut(&mut self, entry_index: usize) -> Option<&mut T> {
        self.entries.get_mut(entry_index)
    }

    pub fn clear(&mut self) {
        self.entries.clear();
        self.hashes.clear();
        self.slots = None;
    }

    pub fn clear_preserving_slots(&mut self) {
        self.entries.clear();
        self.hashes.clear();
        if let Some(slots) = &mut self.slots {
            if slots.len() <= 1024 {
                slots.fill(EMPTY_SLOT);
            } else {
                self.slots = None;
            }
        }
    }

    #[inline]
    pub fn get_index(&self, hash: u64, mut matches: impl FnMut(&T) -> bool) -> Option<usize> {
        let Some(slots) = &self.slots else {
            return self
                .entries
                .iter()
                .zip(&self.hashes)
                .position(|(entry, entry_hash)| *entry_hash == hash && matches(entry));
        };
        let mask = slots.len() - 1;
        let mut slot_position = (hash as usize) & mask;
        loop {
            let slot_value = slots[slot_position];
            if slot_value == EMPTY_SLOT {
                return None;
            }
            let entry_index = slot_value as usize;
            if self.hashes[entry_index] == hash && matches(&self.entries[entry_index]) {
                return Some(entry_index);
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    #[inline]
    pub fn get(&self, hash: u64, matches: impl FnMut(&T) -> bool) -> Option<&T> {
        self.get_index(hash, matches)
            .map(|entry_index| &self.entries[entry_index])
    }

    #[inline]
    pub fn get_mut(&mut self, hash: u64, matches: impl FnMut(&T) -> bool) -> Option<&mut T> {
        self.get_index(hash, matches)
            .map(|entry_index| &mut self.entries[entry_index])
    }

    #[inline]
    pub fn contains(&self, hash: u64, matches: impl FnMut(&T) -> bool) -> bool {
        self.get_index(hash, matches).is_some()
    }

    pub fn insert_or_get_index(
        &mut self,
        hash: u64,
        matches: impl FnMut(&T) -> bool,
        make: impl FnOnce() -> T,
    ) -> (usize, bool) {
        if let Some(existing_index) = self.get_index(hash, matches) {
            return (existing_index, false);
        }
        let inserted_index = self.push_unchecked(hash, make());
        (inserted_index, true)
    }

    pub fn insert_unique(&mut self, hash: u64, matches: impl FnMut(&T) -> bool, value: T) -> bool {
        if self.contains(hash, matches) {
            return false;
        }
        let _ = self.push_unchecked(hash, value);
        true
    }

    pub fn upsert(
        &mut self,
        hash: u64,
        matches: impl FnMut(&T) -> bool,
        mut update: impl FnMut(&mut T),
        make: impl FnOnce() -> T,
    ) -> usize {
        if let Some(existing_index) = self.get_index(hash, matches) {
            update(&mut self.entries[existing_index]);
            return existing_index;
        }
        self.push_unchecked(hash, make())
    }

    pub fn push_unchecked(&mut self, hash: u64, value: T) -> usize {
        let entry_index = self.entries.len();
        let entry_slot = u32::try_from(entry_index).expect("inline probe table index fits in u32");
        self.entries.push(value);
        self.hashes.push(hash);
        if self.slots.is_none() {
            if self.entries.len() > INLINE_LIMIT {
                self.rebuild_slots(INITIAL_SLOT_CAPACITY);
            }
            return entry_index;
        }
        let current_slot_length = self.slots.as_ref().expect("promoted slots exist").len();
        if self.entries.len() * 2 > current_slot_length {
            self.rebuild_slots(current_slot_length * 2);
            return entry_index;
        }
        let slots = self.slots.as_mut().expect("promoted slots exist");
        let mask = slots.len() - 1;
        let mut slot_position = (hash as usize) & mask;
        while slots[slot_position] != EMPTY_SLOT {
            slot_position = (slot_position + 1) & mask;
        }
        slots[slot_position] = entry_slot;
        entry_index
    }

    fn rebuild_slots(&mut self, requested_capacity: usize) {
        let capacity = requested_capacity
            .next_power_of_two()
            .max(INITIAL_SLOT_CAPACITY);
        let mut slots = vec![EMPTY_SLOT; capacity].into_boxed_slice();
        let mask = capacity - 1;
        for (entry_index, &entry_hash) in self.hashes.iter().enumerate() {
            let entry_slot =
                u32::try_from(entry_index).expect("inline probe table index fits in u32");
            let mut slot_position = (entry_hash as usize) & mask;
            while slots[slot_position] != EMPTY_SLOT {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = entry_slot;
        }
        self.slots = Some(slots);
    }
}

#[cfg(test)]
mod tests {
    use super::{INLINE_LIMIT, InlineProbeTable};

    fn mix(key: u64) -> u64 {
        crate::fnv1a_mix_u64(0xcbf2_9ce4_8422_2325, key)
    }

    #[test]
    fn stays_inline_through_limit_and_promotes_on_next_insert() {
        let mut table: InlineProbeTable<(u64, u64)> = InlineProbeTable::new();
        for key in 0..INLINE_LIMIT as u64 {
            assert!(table.insert_unique(mix(key), |entry| entry.0 == key, (key, key * 10)));
            assert!(!table.is_promoted());
        }
        assert_eq!(table.len(), INLINE_LIMIT);
        let next_key = INLINE_LIMIT as u64;
        assert!(table.insert_unique(
            mix(next_key),
            |entry| entry.0 == next_key,
            (next_key, next_key * 10),
        ));
        assert!(table.is_promoted());
        for key in 0..=next_key {
            assert_eq!(
                table.get(mix(key), |entry| entry.0 == key),
                Some(&(key, key * 10))
            );
        }
        assert!(!table.insert_unique(mix(3), |entry| entry.0 == 3, (3, 999)));
    }

    #[test]
    fn survives_multiple_rehashes_and_preserves_insertion_order() {
        let mut table: InlineProbeTable<(u64, u64)> = InlineProbeTable::with_capacity(8);
        let total = 260u64;
        for key in 0..total {
            let (entry_index, inserted) =
                table.insert_or_get_index(mix(key), |entry| entry.0 == key, || (key, key + 1));
            assert!(inserted);
            assert_eq!(entry_index, key as usize);
        }
        assert!(table.is_promoted());
        assert_eq!(table.len(), total as usize);
        for (position, entry) in table.iter().enumerate() {
            assert_eq!(*entry, (position as u64, position as u64 + 1));
        }
        for key in 0..total {
            let (entry_index, inserted) =
                table.insert_or_get_index(mix(key), |entry| entry.0 == key, || (key, 0));
            assert!(!inserted);
            assert_eq!(entry_index, key as usize);
        }
        assert_eq!(table.get_index(mix(999), |entry| entry.0 == 999), None);
    }

    #[test]
    fn handles_identical_hash_collisions_and_clear() {
        let mut table: InlineProbeTable<(u32, u32)> = InlineProbeTable::new();
        let constant_hash = 0x1234_5678_9abc_def0u64;
        for key in 0..48u32 {
            let entry_index = table.upsert(
                constant_hash,
                |entry| entry.0 == key,
                |entry| entry.1 += 100,
                || (key, key),
            );
            assert_eq!(entry_index, key as usize);
        }
        assert!(table.is_promoted());
        for key in 0..48u32 {
            let entry_index = table.upsert(
                constant_hash,
                |entry| entry.0 == key,
                |entry| entry.1 += 100,
                || (key, 9999),
            );
            assert_eq!(entry_index, key as usize);
            assert_eq!(
                table.get(constant_hash, |entry| entry.0 == key),
                Some(&(key, key + 100))
            );
        }
        assert!(!table.contains(constant_hash, |entry| entry.0 == 999));

        table.clear();
        assert!(table.is_empty());
        assert!(!table.is_promoted());
        assert_eq!(table.get(constant_hash, |entry| entry.0 == 0), None);
        let cloned = table.clone();
        assert_eq!(table, cloned);
    }

    #[test]
    fn clear_preserving_slots_retains_small_promoted_table_and_empties_entries() {
        let mut table: InlineProbeTable<(u64, u64)> = InlineProbeTable::new();
        for key in 0..20u64 {
            assert!(table.insert_unique(mix(key), |entry| entry.0 == key, (key, key * 3)));
        }
        assert!(table.is_promoted());

        table.clear_preserving_slots();
        assert!(table.is_promoted());
        assert!(table.is_empty());
        assert_eq!(table.len(), 0);
        for key in 0..20u64 {
            assert_eq!(table.get(mix(key), |entry| entry.0 == key), None);
        }

        for key in 100..124u64 {
            assert!(table.insert_unique(mix(key), |entry| entry.0 == key, (key, key + 7)));
        }
        assert_eq!(table.len(), 24);
        assert!(table.is_promoted());
        for key in 100..124u64 {
            assert_eq!(
                table.get(mix(key), |entry| entry.0 == key),
                Some(&(key, key + 7))
            );
        }
        assert_eq!(table.get(mix(0), |entry| entry.0 == 0), None);
    }
}
