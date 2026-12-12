/*
  Reusable per-plan / per-worker scratch collections for `psi-to-native`
  verifiers and passes.

  Allocating fresh `HashSet`/`HashMap`/`Vec` containers inside per-function
  loops (`for function in &plan.functions`) creates avoidable heap churn and
  SipHash overhead on every native compile. These types stay allocated across
  functions in a plan or Rayon worker and reset in O(1) (generation stamp bump)
  or by clearing reusable `Vec` capacity.
*/

/// Generation-stamped dense `u32` set with O(1) `clear()` and zero hashing.
///
/// IDs below `MAX_DENSE_LEN` (`65_536`) are tracked directly in a flat
/// `Vec<u32>` stamped with `generation`. Clearing increments `generation`
/// without zeroing memory (only zeroing on `u32::MAX` wraparound). Any sparse
/// ID `>= MAX_DENSE_LEN` falls back to a sorted `overflow` vector so synthetic
/// or uncompacted large IDs cannot trigger oversized allocations.
#[derive(Debug, Clone)]
pub struct StampSet {
    stamps: Vec<u32>,
    generation: u32,
    overflow: Vec<u32>,
}

impl Default for StampSet {
    fn default() -> Self {
        Self::new()
    }
}

impl StampSet {
    pub const MAX_DENSE_LEN: usize = 65_536;

    pub fn new() -> Self {
        Self {
            stamps: Vec::new(),
            generation: 1,
            overflow: Vec::new(),
        }
    }

    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            stamps: Vec::with_capacity(capacity.min(Self::MAX_DENSE_LEN)),
            generation: 1,
            overflow: Vec::new(),
        }
    }

    /// Resets the set in O(1) without releasing backing memory.
    #[inline]
    pub fn clear(&mut self) {
        self.overflow.clear();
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

    /// Inserts `id`, returning `true` if it was not already present.
    #[inline]
    pub fn insert(&mut self, id: u32) -> bool {
        let idx = id as usize;
        if idx < Self::MAX_DENSE_LEN {
            if idx >= self.stamps.len() {
                let next_len = (idx + 1).next_power_of_two().min(Self::MAX_DENSE_LEN);
                self.stamps.resize(next_len, 0);
            }
            let slot = &mut self.stamps[idx];
            if *slot == self.generation {
                false
            } else {
                *slot = self.generation;
                true
            }
        } else {
            if let Some(&last_id) = self.overflow.last() {
                match last_id.cmp(&id) {
                    std::cmp::Ordering::Less => {
                        self.overflow.push(id);
                        return true;
                    }
                    std::cmp::Ordering::Equal => return false,
                    std::cmp::Ordering::Greater => {}
                }
            }
            match self.overflow.binary_search(&id) {
                Ok(_) => false,
                Err(pos) => {
                    self.overflow.insert(pos, id);
                    true
                }
            }
        }
    }

    #[inline]
    pub fn contains(&self, id: u32) -> bool {
        let idx = id as usize;
        if idx < self.stamps.len() {
            self.stamps[idx] == self.generation
        } else if idx >= Self::MAX_DENSE_LEN && !self.overflow.is_empty() {
            self.overflow.binary_search(&id).is_ok()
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
/// between `u32` and `Option<V>`.
#[derive(Debug, Clone)]
pub struct StampMap<V> {
    stamps: Vec<u32>,
    values: Vec<Option<V>>,
    generation: u32,
    overflow: Vec<(u32, V)>,
}

impl<V> Default for StampMap<V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<V> StampMap<V> {
    pub const MAX_DENSE_LEN: usize = 65_536;

    pub fn new() -> Self {
        Self {
            stamps: Vec::new(),
            values: Vec::new(),
            generation: 1,
            overflow: Vec::new(),
        }
    }

    pub fn with_capacity(capacity: usize) -> Self {
        let clamped = capacity.min(Self::MAX_DENSE_LEN);
        Self {
            stamps: Vec::with_capacity(clamped),
            values: Vec::with_capacity(clamped),
            generation: 1,
            overflow: Vec::new(),
        }
    }

    /// Resets the map in O(1) for `Copy` / trivial-drop values without freeing
    /// backing capacity.
    #[inline]
    pub fn clear(&mut self) {
        self.overflow.clear();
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

    #[inline]
    pub fn insert(&mut self, id: u32, value: V) -> Option<V> {
        let idx = id as usize;
        if idx < Self::MAX_DENSE_LEN {
            if idx >= self.stamps.len() {
                let next_len = (idx + 1).next_power_of_two().min(Self::MAX_DENSE_LEN);
                self.stamps.resize(next_len, 0);
                self.values.resize_with(next_len, || None);
            }
            let stamp = &mut self.stamps[idx];
            if *stamp == self.generation {
                self.values[idx].replace(value)
            } else {
                *stamp = self.generation;
                self.values[idx] = Some(value);
                None
            }
        } else {
            if let Some((last_id, last_value)) = self.overflow.last_mut() {
                match (*last_id).cmp(&id) {
                    std::cmp::Ordering::Less => {
                        self.overflow.push((id, value));
                        return None;
                    }
                    std::cmp::Ordering::Equal => {
                        return Some(std::mem::replace(last_value, value));
                    }
                    std::cmp::Ordering::Greater => {}
                }
            }
            match self.overflow.binary_search_by_key(&id, |(k, _)| *k) {
                Ok(pos) => Some(std::mem::replace(&mut self.overflow[pos].1, value)),
                Err(pos) => {
                    self.overflow.insert(pos, (id, value));
                    None
                }
            }
        }
    }

    #[inline]
    pub fn get(&self, id: u32) -> Option<&V> {
        let idx = id as usize;
        if idx < self.stamps.len() {
            if self.stamps[idx] == self.generation {
                self.values[idx].as_ref()
            } else {
                None
            }
        } else if idx >= Self::MAX_DENSE_LEN && !self.overflow.is_empty() {
            self.overflow
                .binary_search_by_key(&id, |(k, _)| *k)
                .ok()
                .map(|pos| &self.overflow[pos].1)
        } else {
            None
        }
    }

    #[inline]
    pub fn get_mut(&mut self, id: u32) -> Option<&mut V> {
        let idx = id as usize;
        if idx < self.stamps.len() {
            if self.stamps[idx] == self.generation {
                self.values[idx].as_mut()
            } else {
                None
            }
        } else if idx >= Self::MAX_DENSE_LEN && !self.overflow.is_empty() {
            self.overflow
                .binary_search_by_key(&id, |(k, _)| *k)
                .ok()
                .map(|pos| &mut self.overflow[pos].1)
        } else {
            None
        }
    }

    #[inline]
    pub fn get_or_insert_with(&mut self, id: u32, default: impl FnOnce() -> V) -> &mut V {
        let idx = id as usize;
        if idx < Self::MAX_DENSE_LEN {
            if idx >= self.stamps.len() {
                let next_len = (idx + 1).next_power_of_two().min(Self::MAX_DENSE_LEN);
                self.stamps.resize(next_len, 0);
                self.values.resize_with(next_len, || None);
            }
            let stamp = &mut self.stamps[idx];
            if *stamp != self.generation {
                *stamp = self.generation;
                self.values[idx] = Some(default());
            }
            self.values[idx].as_mut().expect("stamped slot initialized")
        } else {
            match self.overflow.binary_search_by_key(&id, |(k, _)| *k) {
                Ok(pos) => &mut self.overflow[pos].1,
                Err(pos) => {
                    self.overflow.insert(pos, (id, default()));
                    &mut self.overflow[pos].1
                }
            }
        }
    }

    #[inline]
    pub fn remove(&mut self, id: u32) -> Option<V> {
        let idx = id as usize;
        if idx < self.stamps.len() {
            if self.stamps[idx] == self.generation {
                self.stamps[idx] = 0;
                self.values[idx].take()
            } else {
                None
            }
        } else if idx >= Self::MAX_DENSE_LEN && !self.overflow.is_empty() {
            self.overflow
                .binary_search_by_key(&id, |(k, _)| *k)
                .ok()
                .map(|pos| self.overflow.remove(pos).1)
        } else {
            None
        }
    }

    #[inline]
    pub fn contains_key(&self, id: u32) -> bool {
        let idx = id as usize;
        if idx < self.stamps.len() {
            self.stamps[idx] == self.generation
        } else if idx >= Self::MAX_DENSE_LEN && !self.overflow.is_empty() {
            self.overflow.binary_search_by_key(&id, |(k, _)| *k).is_ok()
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
        for i in 0..32u32 {
            assert!(set.contains(&i));
        }
        assert!(!set.contains(&32));
    }
}
