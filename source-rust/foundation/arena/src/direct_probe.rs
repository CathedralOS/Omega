//! Open-addressed table with inline slots and an O(1) reset.
//!
//! Each slot holds its epoch, key and value together, so a hit reads one
//! place. A slot is occupied when its epoch equals the table's. The slot count
//! is a power of two and at most half the slots are occupied, so a probe
//! always reaches an empty slot. There is no removal, which keeps probe chains
//! unbroken.
//!
//! Choose this for scratch tables cleared once per machine or function. Choose
//! [`FlatFnvMap`](crate::FlatFnvMap) when iteration in insertion order matters
//! or values are not `Copy`. The hash is unkeyed: lookups stay correct for any
//! keys, but chosen keys can lengthen probes.

use crate::FnvKey;

const MIN_SLOTS: usize = 16;

#[derive(Debug, Clone, Copy, Default)]
struct Slot<K, V> {
    epoch: u32, // Zero in a fresh slot; never a live epoch.
    key: K,
    value: V,
}

#[derive(Debug, Clone)]
pub struct DirectProbeTable<K, V> {
    slots: Vec<Slot<K, V>>, // Empty, or a power-of-two count.
    len: usize,
    epoch: u32, // Never zero.
}

impl<K: FnvKey + Default, V: Copy + Default> Default for DirectProbeTable<K, V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K: FnvKey + Default, V: Copy + Default> DirectProbeTable<K, V> {
    /// An empty table that allocates on first insertion.
    pub const fn new() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
            epoch: 1,
        }
    }

    /// Room for `capacity` keys without growing.
    pub fn with_capacity(capacity: usize) -> Self {
        let mut table = Self::new();
        if capacity != 0 {
            let slots = capacity
                .checked_mul(2)
                .and_then(usize::checked_next_power_of_two)
                .expect("direct probe table capacity overflow")
                .max(MIN_SLOTS);
            table.slots = vec![Slot::default(); slots];
        }
        table
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Forgets every key and keeps the storage.
    #[inline]
    pub fn clear(&mut self) {
        self.len = 0;
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.slots.fill(Slot::default());
            self.epoch = 1;
        }
    }

    /// Slot holding `key`, or the empty slot where it belongs. Requires slots.
    #[inline]
    fn probe(&self, key: K) -> usize {
        let mask = self.slots.len() - 1;
        let mut index = key.fnv1a_hash() as usize & mask;
        while self.slots[index].epoch == self.epoch && self.slots[index].key != key {
            index = (index + 1) & mask;
        }
        index
    }

    #[inline]
    pub fn get(&self, key: K) -> Option<V> {
        if self.slots.is_empty() {
            return None;
        }
        let slot = &self.slots[self.probe(key)];
        (slot.epoch == self.epoch).then_some(slot.value)
    }

    #[inline]
    pub fn contains_key(&self, key: K) -> bool {
        self.get(key).is_some()
    }

    /// Inserts or replaces, returning the previous value of `key`.
    pub fn insert(&mut self, key: K, value: V) -> Option<V> {
        if (self.len + 1) * 2 > self.slots.len() {
            self.grow();
        }
        let index = self.probe(key);
        let slot = &mut self.slots[index];
        if slot.epoch == self.epoch {
            return Some(std::mem::replace(&mut slot.value, value));
        }
        *slot = Slot {
            epoch: self.epoch,
            key,
            value,
        };
        self.len += 1;
        None
    }

    #[cold]
    fn grow(&mut self) {
        let slots = self
            .slots
            .len()
            .checked_mul(2)
            .expect("direct probe table capacity overflow")
            .max(MIN_SLOTS);
        let previous = std::mem::replace(&mut self.slots, vec![Slot::default(); slots]);
        for slot in previous {
            if slot.epoch == self.epoch {
                let index = self.probe(slot.key);
                self.slots[index] = slot;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{DirectProbeTable, MIN_SLOTS};
    use crate::FnvKey;

    #[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
    struct Colliding(u32);

    impl FnvKey for Colliding {
        fn fnv1a_hash(self) -> u64 {
            u64::MAX // Every probe starts at the last slot and wraps.
        }
    }

    #[test]
    fn inserts_replaces_and_looks_up() {
        let mut table = DirectProbeTable::new();
        assert_eq!(table.get(7u32), None);
        assert_eq!(table.insert(7u32, 1u32), None);
        assert_eq!(table.insert(7, 2), Some(1));
        assert_eq!(table.insert(0, 3), None); // The default key is an ordinary key.
        assert_eq!(
            (table.get(7), table.get(0), table.get(1)),
            (Some(2), Some(3), None)
        );
        assert_eq!(table.len(), 2);
    }

    #[test]
    fn agrees_with_a_reference_map_across_growth_and_clears() {
        let mut table = DirectProbeTable::<u64, u32>::new();
        let mut state = 1u64;
        for round in 0..4 {
            let mut reference = std::collections::BTreeMap::new();
            for value in 0..2_000u32 {
                state = state
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(1);
                let key = (state >> 40) % 1_500;
                assert_eq!(table.insert(key, value), reference.insert(key, value));
                assert!(table.len * 2 <= table.slots.len());
            }
            assert!(table.slots.len().is_power_of_two());
            assert_eq!(table.len(), reference.len());
            for key in 0..1_600 {
                assert_eq!(
                    table.get(key),
                    reference.get(&key).copied(),
                    "round {round}"
                );
            }
            table.clear();
            assert!(table.is_empty());
            assert!((0..1_600).all(|key| !table.contains_key(key)));
        }
    }

    #[test]
    fn colliding_keys_wrap_around_the_table() {
        let mut table = DirectProbeTable::new();
        for key in 0..40 {
            assert_eq!(table.insert(Colliding(key), key), None);
        }
        assert!((0..40).all(|key| table.get(Colliding(key)) == Some(key)));
        assert_eq!(table.get(Colliding(40)), None);
    }

    #[test]
    fn clear_keeps_storage_and_a_wrapped_epoch_revives_nothing() {
        let mut table = DirectProbeTable::with_capacity(8);
        assert_eq!(table.slots.len(), MIN_SLOTS);
        table.insert(1u32, ()); // Stamped with epoch 1, the value reused after the wrap.
        table.epoch = u32::MAX;
        table.len = 0;
        table.insert(2, ());
        table.clear();
        assert_eq!((table.epoch, table.slots.len()), (1, MIN_SLOTS));
        assert!(!table.contains_key(1) && !table.contains_key(2));
    }

    #[test]
    fn requested_capacity_does_not_grow() {
        let mut table = DirectProbeTable::with_capacity(100);
        let slots = table.slots.len();
        for key in 0..100u32 {
            table.insert(key, key);
        }
        assert_eq!(table.slots.len(), slots);
    }
}
