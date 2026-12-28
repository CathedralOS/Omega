// Reusable generation-stamped and sorted scratch collections for per-function `psi-to-code` verifiers and passes.

/// Hash mixer for sparse overflow `u32` IDs (`id >= MAX_DENSE_LEN > 0`).
#[inline]
fn mix_overflow_key(id: u32) -> usize {
    let mut mixed = id.wrapping_mul(0x9e37_79b9);
    mixed ^= mixed >> 16;
    mixed = mixed.wrapping_mul(0x85eb_ca6b);
    (mixed ^ (mixed >> 13)) as usize
}

/// Generation-stamped dense `u32` set with O(1) `clear()` and zero hashing.
///
/// IDs below `MAX_DENSE_LEN` (`65_536`) are tracked directly in a flat
/// `Vec<u32>` stamped with `generation`. Clearing increments `generation`
/// without zeroing memory (only zeroing on `u32::MAX` wraparound). Any sparse
/// ID `>= MAX_DENSE_LEN` falls back to an open-addressed `overflow_keys` table
/// (using `0` as the empty sentinel, since every overflow ID is non-zero) so
/// synthetic or uncompacted large IDs stay O(1) without oversized allocations.
#[derive(Debug, Clone)]
pub struct StampSet {
    stamps: Vec<u32>, // Indexed by `id < MAX_DENSE_LEN`; entry is present iff `stamps[id] == generation`.
    generation: u32, // Never `0` (reserved for empty slots); wraps back to `1` after zeroing `stamps`.
    overflow_keys: Vec<u32>, // Power-of-two open-addressed table for `id >= MAX_DENSE_LEN`; `0` is empty sentinel.
    overflow_occupied: usize, // Live count in `overflow_keys`; triggers 2x growth above 75% load.
}

impl Default for StampSet {
    fn default() -> Self {
        Self::new()
    }
}

impl StampSet {
    pub const MAX_DENSE_LEN: usize = 65_536;
    const INITIAL_OVERFLOW_SLOTS: usize = 16;

    pub fn new() -> Self {
        Self {
            stamps: Vec::new(),
            generation: 1,
            overflow_keys: Vec::new(),
            overflow_occupied: 0,
        }
    }

    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            stamps: Vec::with_capacity(capacity.min(Self::MAX_DENSE_LEN)),
            generation: 1,
            overflow_keys: Vec::new(),
            overflow_occupied: 0,
        }
    }

    /// Resets the set in O(1) without releasing backing memory.
    #[inline]
    pub fn clear(&mut self) {
        if self.overflow_occupied > 0 {
            self.overflow_keys.fill(0);
            self.overflow_occupied = 0;
        }
        self.generation = self.generation.wrapping_add(1);
        if self.generation == 0 {
            self.stamps.fill(0);
            self.generation = 1;
        }
    }

    /// Ensures dense storage can index `0..len` without resizing on insert.
    #[inline]
    pub fn prepare_len(&mut self, len: usize) {
        let clamped = len.min(Self::MAX_DENSE_LEN);
        if self.stamps.len() < clamped {
            self.stamps.resize(clamped, 0);
        }
    }

    #[cold]
    fn grow_overflow(&mut self) {
        let next_slots = if self.overflow_keys.is_empty() {
            Self::INITIAL_OVERFLOW_SLOTS
        } else {
            self.overflow_keys.len() * 2
        };
        let mask = next_slots - 1;
        let mut next_keys = vec![0u32; next_slots];
        for &existing in &self.overflow_keys {
            if existing == 0 {
                continue;
            }
            let mut slot_index = mix_overflow_key(existing) & mask;
            while next_keys[slot_index] != 0 {
                slot_index = (slot_index + 1) & mask;
            }
            next_keys[slot_index] = existing;
        }
        self.overflow_keys = next_keys;
    }

    /// Inserts `id`, returning `true` if it was not already present.
    #[inline]
    pub fn insert(&mut self, id: u32) -> bool {
        let slot_index = id as usize;
        if slot_index < Self::MAX_DENSE_LEN {
            if slot_index >= self.stamps.len() {
                let next_len = (slot_index + 1)
                    .next_power_of_two()
                    .min(Self::MAX_DENSE_LEN);
                self.stamps.resize(next_len, 0);
            }
            let slot = &mut self.stamps[slot_index];
            if *slot == self.generation {
                false
            } else {
                *slot = self.generation;
                true
            }
        } else {
            // Maintain <= 75% load factor using integer multiply to avoid division/floats.
            if (self.overflow_occupied + 1) * 4 > self.overflow_keys.len() * 3 {
                self.grow_overflow();
            }
            let mask = self.overflow_keys.len() - 1;
            let mut slot_index = mix_overflow_key(id) & mask;
            loop {
                let existing = self.overflow_keys[slot_index];
                if existing == id {
                    return false;
                }
                if existing == 0 {
                    self.overflow_keys[slot_index] = id;
                    self.overflow_occupied += 1;
                    return true;
                }
                slot_index = (slot_index + 1) & mask;
            }
        }
    }

    #[inline]
    pub fn contains(&self, id: u32) -> bool {
        let slot_index = id as usize;
        if slot_index < self.stamps.len() {
            self.stamps[slot_index] == self.generation
        } else if slot_index >= Self::MAX_DENSE_LEN && self.overflow_occupied > 0 {
            let mask = self.overflow_keys.len() - 1;
            let mut slot_index = mix_overflow_key(id) & mask;
            loop {
                let existing = self.overflow_keys[slot_index];
                if existing == id {
                    return true;
                }
                if existing == 0 {
                    return false;
                }
                slot_index = (slot_index + 1) & mask;
            }
        } else {
            false
        }
    }
}

/// Generation-stamped dense `u32 -> V` map with O(1) `clear()` and zero hashing.
///
/// Mirrors `StampSet` with a Structure-of-Arrays (SoA) layout: IDs below
/// `MAX_DENSE_LEN` store generation stamps in a tight `Vec<u32>` parallel to
/// `values: Vec<Option<V>>`. `contains_key` and failed lookups only inspect the
/// 4-byte stamp array without touching cold value cache lines or paying padding
/// between `u32` and `Option<V>`. Sparse IDs `>= MAX_DENSE_LEN` use a parallel
/// SoA open-addressed table (`overflow_keys` + `overflow_values`, `0` = empty)
/// with backward-shift deletion.
#[derive(Debug, Clone)]
pub struct StampMap<V> {
    stamps: Vec<u32>, // Parallel to `values`; entry is present iff `stamps[id] == generation`.
    values: Vec<Option<V>>, // SoA value storage so failed lookups touch only the 4-byte `stamps` cache lines.
    generation: u32, // Never `0`; wraps back to `1` after zeroing `stamps` and clearing `values`.
    overflow_keys: Vec<u32>, // Power-of-two open-addressed table for `id >= MAX_DENSE_LEN`; `0` is empty sentinel.
    overflow_values: Vec<Option<V>>, // Parallel to `overflow_keys`.
    overflow_occupied: usize, // Live count in `overflow_keys`; triggers 2x growth above 75% load.
}

impl<V> Default for StampMap<V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<V> StampMap<V> {
    pub const MAX_DENSE_LEN: usize = 65_536;
    const INITIAL_OVERFLOW_SLOTS: usize = 16;

    pub fn new() -> Self {
        Self {
            stamps: Vec::new(),
            values: Vec::new(),
            generation: 1,
            overflow_keys: Vec::new(),
            overflow_values: Vec::new(),
            overflow_occupied: 0,
        }
    }

    pub fn with_capacity(capacity: usize) -> Self {
        let clamped = capacity.min(Self::MAX_DENSE_LEN);
        Self {
            stamps: Vec::with_capacity(clamped),
            values: Vec::with_capacity(clamped),
            generation: 1,
            overflow_keys: Vec::new(),
            overflow_values: Vec::new(),
            overflow_occupied: 0,
        }
    }

    /// Bytes retained by the dense and overflow buffers between functions.
    pub fn retained_bytes(&self) -> usize {
        (self.stamps.capacity() + self.overflow_keys.capacity()) * size_of::<u32>()
            + (self.values.capacity() + self.overflow_values.capacity()) * size_of::<Option<V>>()
    }

    /// Resets the map in O(1) for `Copy` / trivial-drop values without freeing
    /// backing capacity.
    #[inline]
    pub fn clear(&mut self) {
        if self.overflow_occupied > 0 {
            self.overflow_keys.fill(0);
            self.overflow_values.fill_with(|| None);
            self.overflow_occupied = 0;
        }
        self.generation = self.generation.wrapping_add(1);
        if self.generation == 0 {
            self.stamps.fill(0);
            self.values.fill_with(|| None);
            self.generation = 1;
        }
    }

    #[inline]
    pub fn prepare_len(&mut self, len: usize) {
        let clamped = len.min(Self::MAX_DENSE_LEN);
        if self.stamps.len() < clamped {
            self.stamps.resize(clamped, 0);
            self.values.resize_with(clamped, || None);
        }
    }

    #[cold]
    fn grow_overflow(&mut self) {
        let next_slots = if self.overflow_keys.is_empty() {
            Self::INITIAL_OVERFLOW_SLOTS
        } else {
            self.overflow_keys.len() * 2
        };
        let mask = next_slots - 1;
        let mut next_keys = vec![0u32; next_slots];
        let mut next_values = Vec::with_capacity(next_slots);
        next_values.resize_with(next_slots, || None);
        for (existing_key, existing_value) in self
            .overflow_keys
            .drain(..)
            .zip(self.overflow_values.drain(..))
        {
            if existing_key == 0 {
                continue;
            }
            let mut slot_index = mix_overflow_key(existing_key) & mask;
            while next_keys[slot_index] != 0 {
                slot_index = (slot_index + 1) & mask;
            }
            next_keys[slot_index] = existing_key;
            next_values[slot_index] = existing_value;
        }
        self.overflow_keys = next_keys;
        self.overflow_values = next_values;
    }

    #[inline]
    fn find_overflow_slot(&self, id: u32) -> Option<usize> {
        if self.overflow_occupied == 0 {
            return None;
        }
        let mask = self.overflow_keys.len() - 1;
        let mut slot_index = mix_overflow_key(id) & mask;
        loop {
            let existing = self.overflow_keys[slot_index];
            if existing == id {
                return Some(slot_index);
            }
            if existing == 0 {
                return None;
            }
            slot_index = (slot_index + 1) & mask;
        }
    }

    #[inline]
    pub fn insert(&mut self, id: u32, value: V) -> Option<V> {
        let slot_index = id as usize;
        if slot_index < Self::MAX_DENSE_LEN {
            if slot_index >= self.stamps.len() {
                let next_len = (slot_index + 1)
                    .next_power_of_two()
                    .min(Self::MAX_DENSE_LEN);
                self.stamps.resize(next_len, 0);
                self.values.resize_with(next_len, || None);
            }
            let stamp = &mut self.stamps[slot_index];
            if *stamp == self.generation {
                self.values[slot_index].replace(value)
            } else {
                *stamp = self.generation;
                self.values[slot_index] = Some(value);
                None
            }
        } else {
            // Maintain <= 75% load factor using integer multiply to avoid division/floats.
            if (self.overflow_occupied + 1) * 4 > self.overflow_keys.len() * 3 {
                self.grow_overflow();
            }
            let mask = self.overflow_keys.len() - 1;
            let mut slot_index = mix_overflow_key(id) & mask;
            loop {
                let existing = self.overflow_keys[slot_index];
                if existing == id {
                    return self.overflow_values[slot_index].replace(value);
                }
                if existing == 0 {
                    self.overflow_keys[slot_index] = id;
                    self.overflow_values[slot_index] = Some(value);
                    self.overflow_occupied += 1;
                    return None;
                }
                slot_index = (slot_index + 1) & mask;
            }
        }
    }

    #[inline]
    pub fn get(&self, id: u32) -> Option<&V> {
        let slot_index = id as usize;
        if slot_index < self.stamps.len() {
            if self.stamps[slot_index] == self.generation {
                self.values[slot_index].as_ref()
            } else {
                None
            }
        } else if slot_index >= Self::MAX_DENSE_LEN {
            let slot_index = self.find_overflow_slot(id)?;
            self.overflow_values[slot_index].as_ref()
        } else {
            None
        }
    }

    #[inline]
    pub fn get_mut(&mut self, id: u32) -> Option<&mut V> {
        let slot_index = id as usize;
        if slot_index < self.stamps.len() {
            if self.stamps[slot_index] == self.generation {
                self.values[slot_index].as_mut()
            } else {
                None
            }
        } else if slot_index >= Self::MAX_DENSE_LEN {
            let slot_index = self.find_overflow_slot(id)?;
            self.overflow_values[slot_index].as_mut()
        } else {
            None
        }
    }

    #[inline]
    pub fn get_or_insert_with(&mut self, id: u32, default: impl FnOnce() -> V) -> &mut V {
        let slot_index = id as usize;
        if slot_index < Self::MAX_DENSE_LEN {
            if slot_index >= self.stamps.len() {
                let next_len = (slot_index + 1)
                    .next_power_of_two()
                    .min(Self::MAX_DENSE_LEN);
                self.stamps.resize(next_len, 0);
                self.values.resize_with(next_len, || None);
            }
            let stamp = &mut self.stamps[slot_index];
            if *stamp != self.generation {
                *stamp = self.generation;
                self.values[slot_index] = Some(default());
            }
            self.values[slot_index]
                .as_mut()
                .expect("stamped slot initialized")
        } else {
            // Maintain <= 75% load factor using integer multiply to avoid division/floats.
            if (self.overflow_occupied + 1) * 4 > self.overflow_keys.len() * 3 {
                self.grow_overflow();
            }
            let mask = self.overflow_keys.len() - 1;
            let mut slot_index = mix_overflow_key(id) & mask;
            loop {
                let existing = self.overflow_keys[slot_index];
                if existing == id {
                    return self.overflow_values[slot_index]
                        .as_mut()
                        .expect("overflow slot initialized");
                }
                if existing == 0 {
                    self.overflow_keys[slot_index] = id;
                    self.overflow_values[slot_index] = Some(default());
                    self.overflow_occupied += 1;
                    return self.overflow_values[slot_index]
                        .as_mut()
                        .expect("overflow slot initialized");
                }
                slot_index = (slot_index + 1) & mask;
            }
        }
    }

    #[inline]
    pub fn remove(&mut self, id: u32) -> Option<V> {
        let slot_index = id as usize;
        if slot_index < self.stamps.len() {
            if self.stamps[slot_index] == self.generation {
                self.stamps[slot_index] = 0;
                self.values[slot_index].take()
            } else {
                None
            }
        } else if slot_index >= Self::MAX_DENSE_LEN {
            let slot_index = self.find_overflow_slot(id)?;
            let mask = self.overflow_keys.len() - 1;
            let removed = self.overflow_values[slot_index].take();
            self.overflow_keys[slot_index] = 0;
            self.overflow_occupied -= 1;
            let mut hole_index = slot_index;
            let mut probe_index = (hole_index + 1) & mask;
            // Backward-shift deletion: pull subsequent entries in the probe
            // cluster closer to their home slot so we need no tombstones.
            loop {
                let moved_key = self.overflow_keys[probe_index];
                if moved_key == 0 {
                    break;
                }
                let home_index = mix_overflow_key(moved_key) & mask;
                let probe_distance = probe_index.wrapping_sub(home_index) & mask;
                let hole_distance = hole_index.wrapping_sub(home_index) & mask;
                if hole_distance < probe_distance {
                    self.overflow_keys[hole_index] = moved_key;
                    self.overflow_values[hole_index] = self.overflow_values[probe_index].take();
                    self.overflow_keys[probe_index] = 0;
                    hole_index = probe_index;
                }
                probe_index = (probe_index + 1) & mask;
            }
            removed
        } else {
            None
        }
    }

    #[inline]
    pub fn contains_key(&self, id: u32) -> bool {
        let slot_index = id as usize;
        if slot_index < self.stamps.len() {
            self.stamps[slot_index] == self.generation
        } else if slot_index >= Self::MAX_DENSE_LEN {
            self.find_overflow_slot(id).is_some()
        } else {
            false
        }
    }
}

/// Reusable sorted set for non-`u32` `Ord + Copy` keys (such as
/// `LocalStorageSlotId` and `OutgoingArgumentSlotId`), avoiding per-function
/// `HashSet` allocations and SipHash overhead.
#[derive(Debug, Clone)]
pub struct SortedScratchSet<T> {
    items: Vec<T>,
}

impl<T> Default for SortedScratchSet<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T> SortedScratchSet<T> {
    pub fn new() -> Self {
        Self { items: Vec::new() }
    }

    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            items: Vec::with_capacity(capacity),
        }
    }

    #[inline]
    pub fn clear(&mut self) {
        self.items.clear();
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }
}

impl<T: Ord + Copy> SortedScratchSet<T> {
    /// Replaces contents with `iter`, sorting only if the input is not already
    /// non-decreasing. Reuses existing `Vec` capacity across calls.
    pub fn reset_from<I: IntoIterator<Item = T>>(&mut self, iter: I) {
        self.items.clear();
        self.items.extend(iter);
        if self.items.len() > 8 && !self.items.is_sorted() {
            self.items.sort_unstable();
        }
    }

    #[inline]
    pub fn contains(&self, needle: &T) -> bool {
        if self.items.len() <= 8 {
            self.items.contains(needle)
        } else {
            self.items.binary_search(needle).is_ok()
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{SortedScratchSet, StampMap, StampSet};

    #[test]
    fn stamp_set_clears_and_handles_overflow_ids() {
        let mut set = StampSet::new();
        assert!(!set.contains(0));
        assert!(set.insert(0));
        assert!(!set.insert(0));
        assert!(set.insert(42));
        assert!(set.insert(100_000));
        assert!(!set.insert(100_000));
        assert!(set.contains(0));
        assert!(set.contains(42));
        assert!(set.contains(100_000));
        assert!(!set.contains(100_001));

        set.clear();
        assert!(!set.contains(0));
        assert!(!set.contains(42));
        assert!(!set.contains(100_000));

        assert!(set.insert(42));
        assert!(set.contains(42));
        assert!(!set.contains(0));
    }

    #[test]
    fn stamp_set_handles_generation_wraparound() {
        let mut set = StampSet::new();
        set.generation = u32::MAX;
        assert!(set.insert(7));
        assert!(set.contains(7));
        set.clear();
        assert_eq!(set.generation, 1);
        assert!(!set.contains(7));
        assert!(set.insert(7));
        assert!(set.contains(7));
    }

    #[test]
    fn stamp_map_clears_replaces_and_handles_overflow() {
        let mut map = StampMap::new();
        assert_eq!(map.insert(3, "a"), None);
        assert!(map.contains_key(3));
        assert!(!map.contains_key(4));
        assert_eq!(map.get(3), Some(&"a"));
        assert_eq!(map.insert(3, "b"), Some("a"));
        assert_eq!(map.get(3), Some(&"b"));

        assert_eq!(map.insert(90_000, "big"), None);
        assert!(map.contains_key(90_000));
        assert!(!map.contains_key(90_001));
        assert_eq!(map.get(90_000), Some(&"big"));
        assert_eq!(map.insert(90_000, "bigger"), Some("big"));

        map.clear();
        assert!(!map.contains_key(3));
        assert!(!map.contains_key(90_000));
        assert_eq!(map.get(3), None);
        assert_eq!(map.get(90_000), None);
        assert_eq!(map.insert(3, "c"), None);
        assert_eq!(map.get(3), Some(&"c"));
    }

    #[test]
    fn stamp_map_handles_wraparound_remove_and_get_or_insert() {
        let mut map = StampMap::with_capacity(16);
        assert_eq!(*map.get_or_insert_with(4, || 10u64), 10);
        *map.get_mut(4).expect("present") = 20;
        assert_eq!(*map.get_or_insert_with(4, || 999), 20);
        assert_eq!(map.remove(4), Some(20));
        assert!(!map.contains_key(4));
        assert_eq!(map.remove(4), None);

        assert_eq!(*map.get_or_insert_with(90_000, || 55u64), 55);
        assert_eq!(map.remove(90_000), Some(55));
        assert!(!map.contains_key(90_000));

        map.generation = u32::MAX;
        assert_eq!(map.insert(7, 77), None);
        assert!(map.contains_key(7));
        map.clear();
        assert_eq!(map.generation, 1);
        assert!(!map.contains_key(7));
        assert_eq!(map.get(7), None);
    }

    #[test]
    fn sorted_scratch_set_small_and_large_lookup() {
        let mut set = SortedScratchSet::new();
        set.reset_from([5u32, 1, 3]);
        assert!(set.contains(&1));
        assert!(set.contains(&3));
        assert!(set.contains(&5));
        assert!(!set.contains(&2));

        set.reset_from((0..32u32).rev());
        for member_index in 0..32u32 {
            assert!(set.contains(&member_index));
        }
        assert!(!set.contains(&32));
    }

    #[test]
    fn stamp_set_and_map_overflow_rehash_and_backward_shift_remove() {
        let mut set = StampSet::new();
        for offset in (0..80u32).rev() {
            let id = 100_000 + offset * 3;
            assert!(set.insert(id));
            assert!(!set.insert(id));
        }
        for offset in 0..80u32 {
            let id = 100_000 + offset * 3;
            assert!(set.contains(id));
            assert!(!set.contains(id + 1));
        }
        set.clear();
        for offset in 0..80u32 {
            assert!(!set.contains(100_000 + offset * 3));
        }
        assert!(set.insert(100_000));
        assert!(set.contains(100_000));

        let mut map = StampMap::new();
        for offset in (0..80u32).rev() {
            let id = 200_000 + offset * 5;
            assert_eq!(map.insert(id, u64::from(offset) * 10), None);
        }
        // Remove every even offset to exercise backward-shift deletion across probe clusters.
        for offset in (0..80u32).step_by(2) {
            let id = 200_000 + offset * 5;
            assert_eq!(map.remove(id), Some(u64::from(offset) * 10));
            assert_eq!(map.remove(id), None);
            assert!(!map.contains_key(id));
        }
        for offset in 0..80u32 {
            let id = 200_000 + offset * 5;
            if offset % 2 == 0 {
                assert_eq!(map.get(id), None);
            } else {
                assert_eq!(map.get(id), Some(&(u64::from(offset) * 10)));
                assert_eq!(*map.get_or_insert_with(id, || 999), u64::from(offset) * 10);
            }
        }
        // Re-insert deleted keys via `get_or_insert_with` and verify clear reuses capacity.
        for offset in (0..80u32).step_by(2) {
            let id = 200_000 + offset * 5;
            assert_eq!(
                *map.get_or_insert_with(id, || u64::from(offset) + 1),
                u64::from(offset) + 1
            );
            assert_eq!(map.get(id), Some(&(u64::from(offset) + 1)));
        }
        map.clear();
        for offset in 0..80u32 {
            assert!(!map.contains_key(200_000 + offset * 5));
        }
    }
}
